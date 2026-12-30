#!/usr/bin/env python3
"""Pack and check `adapters/leanvm-verifier/fixtures/guest.zz`, the guest's stacked bytecode.

The exporter (`export_leanvm_golden.rs`) writes `bytecode.bin`: the guest's stacked bytecode, 2^23 little-endian
u64 words, bus coordinate (slot) `s` of instruction `pc` at word `s * 2^19 + pc`. `guest.zz` is that file, packed:

    zlib(level 9, no preset dictionary)(
        u32 LE  distinct    the number of dictionary words
        u32 LE  code        the instructions before the padding
        distinct x u64 LE   the dictionary
        for each slot 3..15 (twelve): code low bytes, then code high bytes, of each row's u16 dictionary index
    )

Slots 0..3 and 15 are zero. From row `code` on, slot 3 is 4 and slot 4 is 1 (the padding instruction), the others
zero. `vectors::guest_words` in the verifier decodes exactly this.

    python3 -I patches/guest_zz.py check GUEST_ZZ BYTECODE_BIN
        Decodes GUEST_ZZ as the verifier does and compares it word for word with BYTECODE_BIN.

    python3 -I patches/guest_zz.py pack BYTECODE_BIN OUT [--like GUEST_ZZ]
        Packs BYTECODE_BIN. The dictionary order is free (any order decodes to the same words); the checked-in file's
        is not derived from the bytecode, so `--like` takes it from an existing file, and the result is then
        byte-identical to that file. Without it the order is each word's first occurrence, slot by slot, row by row.

Python's zlib is the reference deflate here (`zlib.ZLIB_RUNTIME_VERSION`, 1.2.12 when the fixture was checked);
another deflate implementation may produce other bytes for the same payload.
"""

import hashlib
import struct
import sys
import zlib

ROWS = 1 << 19
WORDS = 1 << 23
FIRST, COUNT = 3, 12
PADDING = {3: 4, 4: 1}


def read_words(path):
    data = open(path, "rb").read()
    if len(data) != 8 * WORDS:
        sys.exit(f"{path}: {len(data)} bytes, expected {8 * WORDS}")
    return struct.unpack(f"<{WORDS}Q", data)


def decode(zz):
    raw = zlib.decompress(zz)
    distinct, code = struct.unpack_from("<II", raw)
    dictionary = struct.unpack_from(f"<{distinct}Q", raw, 8)
    columns = raw[8 + 8 * distinct :]
    if not 0 < code <= ROWS or len(columns) != 2 * code * COUNT:
        sys.exit("malformed payload")
    words = [0] * WORDS
    for j in range(COUNT):
        block = columns[2 * code * j : 2 * code * (j + 1)]
        low, high = block[:code], block[code:]
        base = (FIRST + j) * ROWS
        for row in range(code):
            words[base + row] = dictionary[low[row] | high[row] << 8]
        pad = PADDING.get(FIRST + j, 0)
        for row in range(code, ROWS):
            words[base + row] = pad
    return raw, dictionary, code, words


def code_of(words):
    """The rows before the padding: one past the last row that is not the padding instruction."""
    for row in range(ROWS - 1, -1, -1):
        if any(words[s * ROWS + row] != PADDING.get(s, 0) for s in range(16)):
            return row + 1
    return 0


def pack(words, order=None):
    for s in [0, 1, 2, 15]:
        if any(words[s * ROWS : (s + 1) * ROWS]):
            sys.exit(f"slot {s} is not zero")
    code = code_of(words)
    used = [words[(FIRST + j) * ROWS + row] for j in range(COUNT) for row in range(code)]
    if order is None:
        order = list(dict.fromkeys(used))
    index = {word: i for i, word in enumerate(order)}
    if set(index) != set(used) or len(order) != len(index) or len(order) > 1 << 16:
        sys.exit("the dictionary does not hold exactly the bytecode's words")
    payload = bytearray(struct.pack("<II", len(order), code))
    payload += struct.pack(f"<{len(order)}Q", *order)
    for j in range(COUNT):
        rows = [index[words[(FIRST + j) * ROWS + row]] for row in range(code)]
        payload += bytes(i & 0xFF for i in rows) + bytes(i >> 8 for i in rows)
    return zlib.compress(bytes(payload), 9)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def main(argv):
    if len(argv) == 4 and argv[1] == "check":
        zz = open(argv[2], "rb").read()
        raw, _, code, words = decode(zz)
        expected = read_words(argv[3])
        decoded = struct.pack(f"<{WORDS}Q", *words)
        print(f"guest.zz      {sha(zz)}  ({len(zz)} B, {code} instructions)")
        print(f"decoded       {sha(decoded)}")
        print(f"bytecode.bin  {sha(struct.pack(f'<{WORDS}Q', *expected))}")
        print(f"zlib level 9 of the payload is the file: {zlib.compress(raw, 9) == zz}")
        if tuple(words) != expected:
            sys.exit("MISMATCH")
        print("OK: guest.zz decodes to bytecode.bin")
    elif len(argv) in (4, 6) and argv[1] == "pack":
        order = None
        if len(argv) == 6:
            if argv[4] != "--like":
                sys.exit(__doc__)
            order = list(decode(open(argv[5], "rb").read())[1])
        zz = pack(read_words(argv[2]), order)
        open(argv[3], "wb").write(zz)
        print(f"{argv[3]}  {sha(zz)}  ({len(zz)} B)")
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv)
