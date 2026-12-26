//! Independent inputs to the six optimized Tarn arithmetic stages. Each
//! record is 424 inputs followed by 21 answers, all 24-byte wire elements.
use super::{
    COLS, Eq11, FINAL, Folded, Kernel, NEXT, OPENINGS, Positions, Publics, ROUNDS, SHIFT, Values,
    air, beep, claims, native, select,
};
use starkryoshka_field::{Ef, Fp};
use starkryoshka_rvm::{
    Key,
    air::{Air, Native, Relation, Row},
    gkr::LEAVES,
};

fn bus_value(words: &[Fp; 9], public: &Publics) -> crate::Result<Ef> {
    let key = Key::CORE_SHRINK;
    let relation = Relation::new(
        &mut Native,
        &key.layout,
        key.program.map(Ef::from_base),
        &words.map(Ef::from_base),
        public.bus,
        public.alpha,
        |_, x| x.inv(),
    )
    .ok_or(crate::Error::Inner)?;
    let selectors = key.layout.selectors_at_point(&mut Native, &public.point);
    let row = Row::new(
        |i| public.main[i],
        |i| public.main[COLS + i],
        |_| Ef::ZERO,
        |_| Ef::ZERO,
    );
    let terms = key.layout.terms(&mut Native, &row, &selectors, &relation);
    let mut eq = [Ef::ZERO; LEAVES];
    beep::eq_fill(&public.term, &mut eq);
    Ok(eq
        .iter()
        .enumerate()
        .map(|(i, &weight)| {
            let num = terms.num.get(i).copied().unwrap_or(Ef::ZERO);
            let den = terms.den.get(i).copied().unwrap_or(Ef::ONE);
            weight * (num + public.lambda * den)
        })
        .sum())
}

#[test]
fn arithmetic_vectors_for_lean() -> Result<(), Box<dyn std::error::Error>> {
    let Some(path) = std::env::var_os("STAGE_B_RVM_ARITHMETIC") else {
        return Ok(());
    };
    let mut seed = 0xafa1_4504_7bd5_f193_u64;
    let mut data = Vec::new();
    for case in 0..258 {
        let mut limb = || match case {
            0 => Fp::ZERO,
            1 => Fp::MINUS_ONE,
            _ => {
                seed ^= seed << 13;
                seed ^= seed >> 7;
                seed ^= seed << 17;
                Fp::from_u64(seed)
            }
        };
        let words = core::array::from_fn(|_| limb());
        let mut public = Publics {
            roots: core::array::from_fn(|_| core::array::from_fn(|_| limb())),
            first: limb(),
            ..Publics::default()
        };
        let mut fields: Vec<Ef> = words
            .iter()
            .chain(public.roots.as_flattened())
            .chain([&public.first])
            .copied()
            .map(Ef::from_base)
            .collect();
        let mut draw = || {
            let x = Ef([limb(), limb(), limb()]);
            fields.push(x);
            x
        };
        public.visit(|x| *x = draw());
        let (alpha, delta) = (draw(), draw());
        let point: [_; ROUNDS] = core::array::from_fn(|_| draw());
        let cur: [_; COLS] = core::array::from_fn(|_| draw());
        let next: [_; NEXT.len()] = core::array::from_fn(|_| draw());
        let shift: [_; SHIFT.len()] = core::array::from_fn(|_| draw());
        let coins = core::array::from_fn(|_| draw());
        let poly: [_; FINAL] = core::array::from_fn(|_| draw());
        let gamma = draw();
        let z0: [_; 4] = core::array::from_fn(|_| draw());
        let z1: [_; 4] = core::array::from_fn(|_| draw());
        let xs: [_; 13] = core::array::from_fn(|_| Ef::from_base(limb()));
        let pts: [_; 10] = core::array::from_fn(|_| Ef::from_base(limb()));
        fields.extend(xs);
        fields.extend(pts);
        assert_eq!(fields.len(), 424);
        let relation = air::evaluate(
            &cur,
            &next,
            &shift,
            &select::evaluate(&point),
            &air::Consts::new(public.coins, public.roots),
            alpha,
        );
        let replay = native::replay(&Key::CORE_SHRINK, &words, &public)?;
        let weight = delta.pow(OPENINGS as u64);
        let openings: Vec<_> = cur.into_iter().chain(next).chain(shift).collect();
        let mut value = Values(beep::horner(&openings, delta));
        let pos = Positions::new();
        claims::emit(&pos, &replay, &public, weight, delta, &mut value);
        let mut folded = Folded {
            eq: Eq11::new(&coins),
            poly: &poly,
            total: Ef::ZERO,
        };
        let mut power = Ef::ONE;
        for (col, offset) in Kernel::offsets() {
            let kernel = Kernel::at(&point, &coins, offset);
            folded.total += power * (kernel[0] * poly[2 * col] + kernel[1] * poly[2 * col + 1]);
            power *= delta;
        }
        claims::emit(&pos, &replay, &public, weight, delta, &mut folded);
        let mut rest = Ef::ZERO;
        power = gamma;
        for z in z0.into_iter().chain(xs) {
            rest += power
                * beep::eq_powers(coins.last_chunk().ok_or("coins")?, z)
                * beep::horner(&poly, z.pow(32));
            power *= gamma;
        }
        fields.extend([
            relation,
            replay.sum,
            bus_value(&words, &public)?,
            replay.air,
            value.0,
            folded.total,
            rest,
        ]);
        fields.extend(z1.into_iter().chain(pts).map(|x| beep::horner(&poly, x)));
        assert_eq!(fields.len(), 445);
        data.extend(fields.into_iter().flat_map(Ef::to_be_bytes));
    }
    std::fs::write(path, data)?;
    Ok(())
}
