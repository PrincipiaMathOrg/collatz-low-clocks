import Collatz.Community.Ledger.Row314Gate20Coverage

/-! Eight ordinary shortcuts per table lookup. Each table entry is kernel-checked
against the original exact affine iterator on the complete finite phase space. -/
namespace CollatzConjecture.Row314Gate20Fast
open Axis40Witness (Tr lab labA labC labS cent)
set_option maxRecDepth 95000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 8192
private def tape : Nat := 0x19a119a0088b088a02d902d802d902d802d902cf00f300f200f300ee00f300f200f300ec00f300ec005100500051005000f300e900f300e9001b001a00510050088b08030051004c0051004c0051004c02d902a2001b001a02d9029c001b001a02d902950051004a0051004a0051004a000900080009000802d90287001b001a02d9027e02d9027e005100470051004700f300d100510047001b00170051004700f300ce00f300ce000900080009000800f300ca00f300ca005100430009000802d9025102d90251001b0016001b001600510041001b001600510040001b001600f300be00090007000900070009000700f300bc00f300bc0051003e00090008088b066800f300b600f300b600f300b600f300b3001b00140051003b001b001400f300af00f300af001b0014001b0014001b0013001b0013001b0013001b001400f300a700510038005100380051003800f300a400030002088b05b10003000202d901df00f300a100f300a100f300a1005100350051003500f3009b00030002088b055700f3009800f3009800f3009802d901bd001b001100510031001b0011001b0010001b0010001b0011001b00110051002f0051002f0051002f001b001100f3008900f30089000900050009000500f300860009000502d9018b000900050051002b0051002c0051002c0051002c001b000e001b000e00f3007d00030002088b044502d9016c00f3007900f3007900f300760051002802d9015e005100280051002600510026001b000d001b000d005100250051002500090004001b000d02d9013f00f3006b00f3006b00f3006b00f300670009000400f3006500090004088b037a001b000b001b000b001b000b001b000b001b000b00f3005e0009000400f3005b00f3005b001b000a001b000a02d90107001b000a0051001d001b000a0051001c0051001c000300010003000102d900f202d900f200f300500003000100f3004c00f3004c0051001a0051001a001b00080051001a00f300470051001a02d900ce001b0008001b0008001b00080051001600510016001b00070003000102d900b602d900b60051001400510014005100130051001400f300380051001402d900a102d900a100090002000900020051001100510011005100110009000202d90089001b0005001b0005001b00050051000e0009000202d900790009000200f300260051000d0051000d0051000d001b0004001b00040051000b0009000202d9005b0051000a0051000a0051000a088b00f20009000100f3001a000900010051000800510008000900010009000100f3001400f30014001b0002000900010051000500510005001b0002001b000200510004001b000200f3000a001b000200f30008001b0001001b0001001b000100510002005100020051000100010000088b088a02d902d800f300f200f300f200f300ec0051005000f300e9005100500051004c0051004c001b001a001b001a0051004a0051004a00090008001b001a02d9027e00510047005100470051004700f300ce0009000800f300ca0009000802d90251001b0016001b0016001b0016000900070009000700f300bc0009000800f300b600f300b6001b0014001b001400f300af001b0014001b0013001b00140051003800510038000300020003000200f300a100f300a1005100350003000200f3009800f30098001b0011001b0011001b0010001b00110051002f001b001100f300890009000500090005000900050051002c0051002c001b000e0003000202d9016c00f30079005100280051002800510026001b000d00510025001b000d00f3006b00f3006b0009000400090004001b000b001b000b001b000b0009000400f3005b001b000a001b000a001b000a0051001c0003000102d900f20003000100f3004c0051001a0051001a0051001a001b0008001b0008005100160003000102d900b600510014005100140051001402d900a1000900020051001100090002001b0005001b000500090002000900020051000d0051000d001b0004000900020051000a0051000a0009000100090001005100080009000100f300140009000100510005001b0002001b0002001b0002001b0001001b0001005100020001000002d902d800f300f200510050005100500051004c001b001a0051004a001b001a00510047005100470009000800090008001b0016001b0016000900070009000800f300b6001b0014001b0014001b0014005100380003000200f300a10003000200f30098001b0011001b0011001b001100090005000900050051002c0003000200f3007900510028001b000d001b000d00f3006b00090004001b000b00090004001b000a001b000a00030001000300010051001a0051001a001b00080003000100510014005100140009000200090002001b0005000900020051000d000900020051000a000900010009000100090001001b0002001b0002001b00010001000000f300f200510050001b001a001b001a0051004700090008001b001600090008001b0014001b00140003000200030002001b0011001b0011000900050003000200510028001b000d0009000400090004001b000a000300010051001a00030001005100140009000200090002000900020009000100090001001b00020001000000510050001b001a0009000800090008001b001400030002001b001100030002001b000d00090004000300010003000100090002000900020009000100010000001b001a0009000800030002000300020009000400030001000900020001000000090008000300020003000100010000000300020001000000010000
private def entry (k i : Nat) : Nat × Nat :=
  let v := (tape >>> (32*(2^k-1+i))) % 4294967296
  (v % 65536,v / 65536)

private theorem entries : ∀ k : Fin 9, ∀ i : Fin (2 ^ (k:Nat)),
    entry k i = Axis40Witness.iter k 0 i 1 := by decide +kernel

private def block (k x : Nat) : Nat × Nat :=
  let u := entry k (x % 2^k)
  (u.1 + u.2 * (x / 2^k), u.2)

private def Spec (n x : Nat) (p : Nat × Nat) : Prop :=
  ∀ z, shortcutStep^[n] (x+2^n*z) = p.1 + p.2*z

private theorem block_spec (k x : Nat) (h : k≤8) : Spec k x (block k x) := by
  intro z
  have he := entries ⟨k,by omega⟩ ⟨x % 2^k,Nat.mod_lt _ (pow_pos (by decide : 0 < (2:Nat)) _)⟩
  change entry k (x % 2^k) = Axis40Witness.iter k 0 (x % 2^k) 1 at he
  have iter := Axis40Witness.iter_spec k 0 (x%2^k) 1 (x/2^k+z)
  rw [← he] at iter
  simp only [Nat.zero_mod, Nat.zero_add, Nat.one_mul] at iter
  calc
    shortcutStep^[k] (x+2^k*z) =
      shortcutStep^[k] (x%2^k + 2^k*(x/2^k+z)) := by
        rw [Nat.mul_add,←Nat.add_assoc,Nat.mod_add_div]
    _ = _ := iter.trans (by simp only [block]; ring)

private theorem compose {k n x : Nat} {p q : Nat × Nat}
    (first : Spec k x p) (later : Spec n p.1 q) :
    Spec (n+k) x (q.1,q.2*p.2) := by
  intro z
  rw [Function.iterate_add_apply, Nat.pow_add,
    show x+2^n*2^k*z = x+2^k*(2^n*z) by ring,first,
    show p.1+p.2*(2^n*z)=p.1+2^n*(p.2*z) by ring,later]
  simp only [Nat.mul_assoc]

private def many : Nat → Nat → Nat × Nat
  | 0, x => (x,1)
  | j+1, x =>
      let p := block 8 x
      let q := many j p.1
      (q.1,q.2*p.2)

private theorem many_spec (j x : Nat) : Spec (8*j) x (many j x) := by
  induction j generalizing x with
  | zero => intro z; simp [many]
  | succ j ih =>
    simpa only [Nat.mul_succ,many] using
      compose (block_spec 8 x (by decide)) (ih (block 8 x).1)

private def fast (d x : Nat) : Nat × Nat :=
  let p := block (d%8) x
  let q := many (d/8) p.1
  (q.1,q.2*p.2)

private theorem fast_spec (d x : Nat) : Spec d x (fast d x) := by
  have cert : Spec (8*(d/8)+d%8) x (fast d x) :=
    compose (block_spec (d%8) x (by omega)) (many_spec (d/8) (block (d%8) x).1)
  rwa [show 8*(d/8)+d%8=d by omega] at cert

private def image (d r a s : Nat) : Nat × Nat :=
  let p := fast d (a+s*(r%2^d))
  (p.1,p.2*s)

private theorem image_eq (d r a s : Nat) : image d r a s = Axis40Witness.iter d r a s := by
  have eq (z : Nat) : (image d r a s).1+(image d r a s).2*z =
      (Axis40Witness.iter d r a s).1+(Axis40Witness.iter d r a s).2*z := by
    rw [←Axis40Witness.iter_spec]
    rw [show a+s*(r%2^d+2^d*z)=(a+s*(r%2^d))+2^d*(s*z) by ring,
      fast_spec d (a+s*(r%2^d)) (s*z)]
    simp only [image,Nat.mul_assoc]
  have zero := eq 0
  have one := eq 1
  apply Prod.ext <;> simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_one] at zero one <;> omega

private def fastSame (d res x y : Nat) : Bool :=
  let p := image d res (labA x) (labS x)
  let q := image d res (labA y) (labS y)
  Nat.beq p.1 q.1 && Nat.beq p.2 q.2

private theorem same_eq (d res x y : Nat) : fastSame d res x y = Axis40Witness.same d res x y := by
  simp only [fastSame,image_eq,Axis40Witness.same]

def fastHop (d res cur v u : Nat) : Bool := Nat.beq (labC v) cur && fastSame d res v u

def fastChain (G CS : Tr) (res d : Nat) : Nat → Nat → Nat → Bool
  | 0, _, cur => Nat.beq cur 0
  | n+1, x, cur =>
    fastHop d res cur (lab G (cent CS cur % 65536 + x % 2 ^ (cent CS cur / 65536)))
        (lab G (x / 2 ^ (cent CS cur / 65536) % 65536)) &&
      fastChain G CS res d n (x / 2 ^ (cent CS cur / 65536) / 65536)
        (labC (lab G (x / 2 ^ (cent CS cur / 65536) % 65536)))

def fastLeaf (G CS : Tr) (res d x : Nat) : Bool := fastChain G CS res d (x / 64 % 64) (x / 4096) 1

def fastCover (G CS : Tr) : Nat → Nat → Nat → List Nat → Option (List Nat)
  | 0, _, _, _ => none
  | _, _, _, [] => none
  | f+1, dep, res, x :: xs =>
    cond (Nat.beq (x % 64) dep)
      (cond (fastLeaf G CS res dep x) (some xs) none)
      (match fastCover G CS f (dep+1) res (x :: xs) with
       | some ys => fastCover G CS f (dep+1) (res + 2 ^ dep) ys
       | none => none)

def fastOk (G CS : Tr) (dep res : Nat) (D : List Nat) : Bool :=
  match fastCover G CS 48 dep res D with
  | some [] => true
  | _ => false


private theorem hop_eq (d r c x y : Nat) : fastHop d r c x y = Axis40Witness.hop d r c x y := by
  simp only [fastHop, Axis40Witness.hop, same_eq]

private theorem chain_eq (G CS : Tr) (r d n x c : Nat) :
    fastChain G CS r d n x c = Axis40Witness.chain G CS r d n x c := by
  induction n generalizing x c with
  | zero => rfl
  | succ n ih => simp only [fastChain,Axis40Witness.chain,hop_eq,ih]

private theorem leaf_eq (G CS : Tr) (r d x : Nat) :
    fastLeaf G CS r d x = Axis40Witness.leaf G CS r d x := by
  simp only [fastLeaf,Axis40Witness.leaf,chain_eq]

private theorem cover_eq (G CS : Tr) (f d r : Nat) (w : List Nat) :
    fastCover G CS f d r w = Axis40Witness.cover G CS f d r w := by
  induction f generalizing d r w with
  | zero => rfl
  | succ f ih =>
    cases w with
    | nil => rfl
    | cons a w =>
      simp only [fastCover,Axis40Witness.cover,leaf_eq,ih]
      cases Axis40Witness.cover G CS f (d+1) r (a::w) <;> rfl

theorem ok_eq (G CS : Tr) (d r : Nat) (w : List Nat) : fastOk G CS d r w = Axis40Witness.ok G CS d r w := by
  unfold fastOk Axis40Witness.ok
  rw [cover_eq]
  cases Axis40Witness.cover G CS 48 d r w with
  | none => rfl
  | some xs => cases xs <;> rfl

theorem accept {d r : Nat} (w : List Nat)
    (h : fastOk Row314Gate20Table.G Row314Gate20Table.CS d r w = true) : Row314Gate20Coverage.On d r :=
  Row314Gate20Coverage.accept w ((ok_eq _ _ _ _ _).symm.trans h)

#print axioms accept
end CollatzConjecture.Row314Gate20Fast
