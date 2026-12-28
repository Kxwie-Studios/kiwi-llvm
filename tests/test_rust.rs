#[repr(C)]
struct Record {
    tag: u32,
    flags: u16,
    value: u64,
}

#[inline(never)]
fn fold_record(rec: &Record) -> u64 {
    let mut acc = (rec.tag as u64) ^ ((rec.flags as u64) << 16) ^ rec.value;
    for i in 0u64..16 {
        acc = match acc & 3 {
            0 => acc.wrapping_add(0x9E37_79B9_7F4A_7C15 ^ i),
            1 => acc.wrapping_mul(0x1000_0000_01B3).rotate_left(7),
            2 => (acc ^ 0xDEAD_BEEF_CAFE_BABE).wrapping_sub(i * 1337),
            _ => acc.rotate_right(11) ^ (i << 3),
        };
    }
    acc
}

fn main() {
    let secret = "KIWI_RUST_SECRET_TOKEN_7331";
    let rec = Record {
        tag: 0x4B49_5749,
        flags: 0x2A4C,
        value: 0x1122_3344_5566_7788,
    };
    let h = fold_record(&rec);
    println!("rust_str={} len={} h={:016x}", secret, secret.len(), h);
}
