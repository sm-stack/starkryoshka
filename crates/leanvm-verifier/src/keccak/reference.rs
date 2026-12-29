//! Dense verifier retained as a differential test oracle.
use super::*;

struct Claim {
    value: E,
    mu: Vec<E>,      // the weight of each instance of a pack
    point: Vec<E>,   // a pack index, then a segment index
    weights: Vec<E>, // the weight of each bit position
}

/// The instance weights of a claim made at the polynomial point `s`: each unit vector's embedding at `s`.
fn instance_weights(s: E) -> Vec<E> {
    let mut powers = [E::ONE; EMBED_BITS];
    for b in 1..EMBED_BITS {
        powers[b] = powers[b - 1] * s;
    }
    RMFE_EMBED
        .iter()
        .map(|&e| (0..EMBED_BITS).filter(|b| e >> b & 1 == 1).map(|b| powers[b]).sum())
        .collect()
}

/// A claim on the states `step` layers below the committed outputs becomes one on the states a layer further down.
fn verify_layer(
    transcript: &mut Transcript,
    shape: KeccakShape,
    step: usize,
    claim: &Claim,
) -> Result<Claim, VerifierError> {
    // 1] The product polynomial: the claim's weighted sum of the packs' unprojected chi.
    let product = transcript.next_scalars(PRODUCT_BITS)?;
    let projected = (0..PRODUCT_BITS)
        .map(|c| {
            let functional = (0..PACK)
                .filter(|&i| RMFE_PROJECT[i] >> c & 1 == 1)
                .map(|i| claim.mu[i])
                .sum::<E>();
            functional * product[c]
        })
        .sum::<E>();
    // iota flips known positions of lane 0 in every instance.
    let segments = eq_kernel(&claim.point[shape.pack_bits()..]);
    let mut iota = E::ZERO;
    for (segment, &weight) in segments.iter().enumerate().take(shape.segments()) {
        let constant = KECCAK_RC[shape.depth * (segment + 1) - step - 1];
        iota += weight
            * (0..64)
                .filter(|z| constant >> z & 1 == 1)
                .map(|z| claim.weights[z])
                .sum::<E>();
    }
    let check = projected + iota * claim.mu.iter().sum::<E>();
    crate::oracle::keccak(check);
    require(check.matches(claim.value), VerifierError::KeccakProduct)?;

    // 2] At a random point a pack is one field element, and the polynomial's value a sumcheck claim.
    let s = layer_point(transcript.sample());
    let mu = instance_weights(s);
    let kappa = mu.iter().sum::<E>();
    let value = poly_eval(&product, s);

    // 3] The pack and the segment.
    let equalities: Vec<_> = claim.point.iter().copied().map(Some).collect();
    let (point, value) = sumcheck(transcript, value, 3, &equalities)?;

    // 4] The bit position: `sum_j w[j] (kappa T[j] + (kappa + T[j + 1]) T[j + 2])`, the weights one more multilinear factor.
    let (local, value) = sumcheck(transcript, value, 4, &[None; LOCAL_BITS])?;
    let t = transcript.next_scalars(3)?;
    // Position `j = 64 lane + z` splits the point in two, so `eq(local, j) = eq_z[z] * eq_lane[lane]`.
    let (eq_z, eq_lane) = (eq_kernel(&local[..6]), eq_kernel(&local[6..]));
    let at_local = claim
        .weights
        .chunks(64)
        .zip(&eq_lane)
        .map(|(lane, &e)| Ok(e * dot(&eq_z, lane)?))
        .sum::<Result<E, VerifierError>>()?;
    crate::oracle::keccak(at_local);
    require(
        (at_local * (kappa * t[0] + (kappa + t[1]) * t[2])).matches(value),
        VerifierError::KeccakLayer,
    )?;

    // 5] `t[k] = sum_j eq[j] T[j + k]`: one claim on the state before chi, then on the round's input through the linear map.
    // Position `j` is `k` columns along from `along(j, 5 - k)`, which moves the lane and keeps `z`.
    let beta = transcript.sample();
    let lane_weights: [E; STATE_LANES] = core::array::from_fn(|lane| {
        let shifted = |k| eq_lane[along(64 * lane, k) / 64];
        eq_lane[lane] + beta * (shifted(4) + beta * shifted(3))
    });
    let weights: Vec<E> = (0..BITS).map(|j| lane_weights[j / 64] * eq_z[j % 64]).collect();
    Ok(Claim {
        value: t[0] + beta * (t[1] + beta * t[2]),
        mu,
        point,
        weights: linear_transpose(&weights)?,
    })
}

/// The weight a claim puts on each slice at the slot point whose eq table is `slots`: the segment's eq times the
/// claim's position weight, on the slots of the states the claim speaks of. Segment `m` holds lane `l` at slot
/// `STATE_LANES * (first + m) + l`, for the first `count` segments.
fn slot_row(shape: KeccakShape, claim: &Claim, first: usize, count: usize, slots: &[E]) -> [E; 64] {
    let segments = eq_kernel(&claim.point[shape.pack_bits()..]);
    let mut row = [E::ZERO; 64];
    for segment in 0..count {
        for (lane, weights) in claim.weights.chunks(64).enumerate() {
            let scale = segments[segment] * slots[STATE_LANES * (first + segment) + lane];
            for (out, &w) in row.iter_mut().zip(weights) {
                *out += scale * w;
            }
        }
    }
    row
}

/// The reduction: a claim on every segment's output at `instance`, `depth` layers down to the committed states, then
/// one opening of them. The last segment's output is the permutation's: `output` weighs its bits (bit `j` is bit
/// `j % 64` of lane `j / 64`) and `output_value` claims the weighted sum at `instance`. The other segments' outputs are
/// committed. `inputs` weighs the input words ([`input_words`]) and `input_value` claims their weighted sum at
/// `instance`, opened at bit level with the committed states. Returns the opening's point and its 64 slices, the bits
/// of `q_keccak` there.
pub(crate) fn verify_keccak(
    transcript: &mut Transcript,
    shape: KeccakShape,
    instance: &[E],
    (output, output_value): (&[E], E),
    (inputs, input_value): (&[E], E),
) -> Result<(Vec<E>, Vec<E>), VerifierError> {
    // `replay_unchecked` reaches this with a child's announced shape, where the contract is an error and
    // never a panic. The pack bound is what keeps `pack_bits` below from underflowing, and the depth one what keeps
    // the round constants' and the segments' indices in range.
    require(
        instance.len() == shape.log_steps
            && output.len() == BITS
            && inputs.len() <= INPUT_WORDS
            && shape.log_steps >= PACK_BITS
            && shape.depth > 0
            && ROUNDS.is_multiple_of(shape.depth),
        VerifierError::AnnouncedTableSizes,
    )?;
    // The first claim, at a random segment, is multilinear in it.
    let segment_bits = log2_ceil(shape.segments() as u64);
    let segment = transcript.samples(segment_bits);
    let point = [&instance[PACK_BITS..], &segment[..]].concat();
    let committed = transcript.next_scalar()?;
    let first = Claim {
        value: committed + eq_kernel(&segment)[shape.segments() - 1] * output_value,
        mu: eq_kernel(&instance[..PACK_BITS]),
        point,
        weights: output.to_vec(),
    };
    let mut claim = verify_layer(transcript, shape, 0, &first)?;
    for step in 1..shape.depth {
        claim = verify_layer(transcript, shape, step, &claim)?;
    }

    // Three claims on q_keccak: the inputs' the layers leave, and at `instance` the committed outputs' and the input
    // words'. Batched by the powers of gamma, one sumcheck over the step then the slot, then the 64 slices there.
    let gamma = transcript.sample();
    let value = claim.value + gamma * (committed + gamma * input_value);
    let (at, value) = sumcheck(transcript, value, 3, &vec![None; shape.log_steps + shape.slot_bits()])?;
    let slices = transcript.next_scalars(K_BITS)?;
    let (step, slot) = at.split_at(shape.log_steps);
    let slots = eq_kernel(slot);
    let (low, pack) = step.split_at(PACK_BITS);
    let on_inputs = multilinear_eval(&claim.mu, low)? * eq_eval(&claim.point[..shape.pack_bits()], pack)?;
    let on_instance = eq_eval(instance, step)?;
    let inputs_row = slot_row(shape, &claim, 0, shape.segments(), &slots);
    let committed_row = slot_row(shape, &first, 1, shape.segments() - 1, &slots);
    let words_row = input_slice_weights(inputs, &slots);
    let weights: Vec<E> = (0..K_BITS)
        .map(|z| on_inputs * inputs_row[z] + on_instance * gamma * (committed_row[z] + gamma * words_row[z]))
        .collect();
    crate::oracle::keccak(dot(&weights, &slices)?);
    require(dot(&weights, &slices)?.matches(value), VerifierError::KeccakOpening)?;
    Ok((at, slices))
}
