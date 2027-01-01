import Collatz.Ledger.PowerSignedWindows
import Collatz.Community.Ledger.AffineHelperChain

/-!
# Cross between different signed centres

Two generators of the graph of cycle states come from t = -3, -7.
Three additional centres give short paths at the small thresholds.
The signed calculation only finds the paths. The kernel replays each
meeting of the two *positive* affine forms from scratch. Regenerate
the five-centre data with collatz/code/h1_signed_hubs.py --lean-data.
-/
namespace CollatzConjecture.PowerHubPaths
open PowerSignedDepth (addr)
open PowerSignedWindows (rule)
open ThreeHeightSixGateCertificates (Form value)
open AffineHelperChain (Chain Hop)
open ThreeLowPairRank (Q)
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option exponentiation.threshold 8192
set_option maxRecDepth 90000
set_option maxHeartbeats 150000000

structure Code where
  b : ℕ
  depth : ℕ
  trits : ℕ
  reverse : Bool

structure Route where
  level : ℕ
  codes : List Code

def route : ℕ → Route
  | 0 => ⟨55,[⟨15783,66,3,false⟩,⟨15783,63,5,true⟩,⟨15783,67,1,false⟩]⟩
  | 1 => ⟨82,[⟨143,95,0,false⟩,⟨7,65,15,false⟩,⟨7,76,4,true⟩]⟩
  | 2 => ⟨64,[]⟩
  | 3 => ⟨68,[⟨3,65,3,false⟩,⟨7,68,1,false⟩,⟨7,63,6,true⟩,⟨7,72,0,false⟩]⟩
  | 4 => ⟨45,[]⟩
  | 5 => ⟨56,[⟨19,54,4,false⟩]⟩
  | 6 => ⟨61,[]⟩
  | 7 => ⟨129,[⟨7,129,1,false⟩,⟨7,130,0,true⟩,⟨3,130,0,true⟩]⟩
  | 8 => ⟨95,[⟨7,63,22,true⟩,⟨7,96,0,false⟩,⟨7,95,1,true⟩]⟩
  | 9 => ⟨129,[⟨3,130,0,false⟩,⟨7,130,0,false⟩,⟨7,130,0,true⟩,⟨7,97,22,false⟩]⟩
  | 10 => ⟨129,[⟨3,130,0,false⟩,⟨7,130,0,false⟩,⟨7,130,0,true⟩,⟨7,118,8,false⟩]⟩
  | 11 => ⟨125,[⟨3,117,6,false⟩,⟨7,126,0,false⟩,⟨7,126,0,true⟩,⟨7,63,42,false⟩]⟩
  | 12 => ⟨145,[⟨7,93,32,true⟩,⟨7,141,0,false⟩,⟨7,140,1,true⟩]⟩
  | 13 => ⟨76,[]⟩
  | 14 => ⟨129,[]⟩
  | 15 => ⟨129,[]⟩
  | 16 => ⟨145,[⟨7,140,1,false⟩,⟨7,131,10,true⟩,⟨7,146,0,false⟩,⟨7,146,0,true⟩,⟨3,146,0,true⟩]⟩
  | 17 => ⟨145,[⟨7,142,0,true⟩,⟨7,139,2,false⟩,⟨7,140,1,true⟩]⟩
  | 18 => ⟨218,[⟨3,219,0,false⟩,⟨7,219,0,false⟩,⟨7,219,0,true⟩,⟨7,63,104,false⟩]⟩
  | 19 => ⟨213,[⟨7,208,1,false⟩,⟨7,201,8,true⟩,⟨7,213,0,false⟩,⟨7,213,0,true⟩,⟨3,207,4,true⟩]⟩
  | 20 => ⟨145,[]⟩
  | 21 => ⟨153,[⟨7,149,0,false⟩,⟨7,148,1,true⟩]⟩
  | 22 => ⟨129,[]⟩
  | 23 => ⟨213,[]⟩
  | 24 => ⟨213,[⟨3,207,4,false⟩,⟨7,213,0,false⟩,⟨7,213,0,true⟩,⟨7,198,10,false⟩,⟨7,207,1,true⟩]⟩
  | 25 => ⟨213,[]⟩
  | 26 => ⟨213,[⟨7,207,1,false⟩,⟨7,198,10,true⟩,⟨7,213,0,false⟩,⟨7,213,0,true⟩,⟨3,207,4,true⟩]⟩
  | 27 => ⟨213,[]⟩
  | 28 => ⟨213,[⟨7,207,1,false⟩,⟨7,198,10,true⟩,⟨7,213,0,false⟩,⟨7,213,0,true⟩,⟨3,207,4,true⟩]⟩
  | 29 => ⟨213,[⟨3,214,0,false⟩,⟨7,214,0,false⟩,⟨7,214,0,true⟩,⟨7,211,2,false⟩,⟨7,213,0,true⟩,⟨3,207,4,true⟩]⟩
  | 30 => ⟨213,[⟨7,207,1,false⟩,⟨7,198,10,true⟩,⟨7,213,0,false⟩,⟨7,213,0,true⟩,⟨3,207,4,true⟩]⟩
  | 31 => ⟨213,[⟨7,207,1,false⟩,⟨7,198,10,true⟩,⟨7,213,0,false⟩,⟨7,213,0,true⟩,⟨3,207,4,true⟩]⟩
  | 32 => ⟨213,[⟨3,214,0,false⟩,⟨7,214,0,false⟩,⟨7,214,0,true⟩,⟨7,211,2,false⟩,⟨7,213,0,true⟩,⟨3,207,4,true⟩]⟩
  | 33 => ⟨129,[]⟩
  | 34 => ⟨129,[]⟩
  | 35 => ⟨164,[⟨7,158,1,false⟩,⟨7,147,12,true⟩,⟨7,165,0,false⟩,⟨7,165,0,true⟩,⟨3,165,0,true⟩]⟩
  | 36 => ⟨202,[⟨7,194,1,false⟩,⟨7,191,4,true⟩,⟨7,197,0,false⟩,⟨7,196,1,true⟩]⟩
  | 37 => ⟨164,[⟨7,158,1,false⟩,⟨7,147,12,true⟩,⟨7,165,0,false⟩,⟨7,165,0,true⟩,⟨3,165,0,true⟩]⟩
  | 38 => ⟨271,[⟨7,126,70,true⟩,⟨7,231,0,false⟩,⟨7,161,70,true⟩,⟨7,266,0,false⟩,⟨7,265,1,true⟩]⟩
  | 39 => ⟨316,[⟨3,306,6,false⟩,⟨7,315,0,false⟩,⟨7,315,0,true⟩,⟨7,303,8,false⟩,⟨7,310,1,true⟩]⟩
  | 40 => ⟨297,[⟨3,295,1,false⟩,⟨7,295,1,false⟩,⟨7,296,0,true⟩,⟨7,284,8,false⟩,⟨7,291,1,true⟩]⟩
  | 41 => ⟨271,[⟨7,126,70,true⟩,⟨7,231,0,false⟩,⟨7,161,70,true⟩,⟨7,266,0,false⟩,⟨7,265,1,true⟩]⟩
  | 42 => ⟨202,[⟨7,194,1,false⟩,⟨7,191,4,true⟩,⟨7,197,0,false⟩,⟨7,196,1,true⟩]⟩
  | 43 => ⟨297,[⟨3,295,1,false⟩,⟨7,295,1,false⟩,⟨7,296,0,true⟩,⟨7,284,8,false⟩,⟨7,291,1,true⟩]⟩
  | 44 => ⟨271,[⟨7,126,70,true⟩,⟨7,231,0,false⟩,⟨7,161,70,true⟩,⟨7,266,0,false⟩,⟨7,265,1,true⟩]⟩
  | 45 => ⟨389,[⟨7,371,1,false⟩,⟨7,348,24,true⟩,⟨7,384,0,false⟩,⟨7,383,1,true⟩]⟩
  | 46 => ⟨324,[⟨7,311,0,false⟩,⟨7,295,16,true⟩,⟨7,319,0,false⟩,⟨7,318,1,true⟩]⟩
  | 47 => ⟨271,[⟨7,126,70,true⟩,⟨7,231,0,false⟩,⟨7,161,70,true⟩,⟨7,266,0,false⟩,⟨7,265,1,true⟩]⟩
  | 48 => ⟨389,[⟨7,371,1,false⟩,⟨7,340,32,true⟩,⟨7,388,0,false⟩,⟨7,387,1,true⟩,⟨3,387,1,true⟩]⟩
  | 49 => ⟨297,[]⟩
  | 50 => ⟨389,[⟨7,371,1,false⟩,⟨7,340,32,true⟩,⟨7,388,0,false⟩,⟨7,387,1,true⟩,⟨3,387,1,true⟩]⟩
  | 51 => ⟨297,[]⟩
  | 52 => ⟨389,[⟨7,371,1,false⟩,⟨7,340,32,true⟩,⟨7,388,0,false⟩,⟨7,387,1,true⟩,⟨3,387,1,true⟩]⟩
  | 53 => ⟨389,[⟨3,387,1,false⟩,⟨7,387,1,false⟩,⟨7,388,0,true⟩,⟨7,340,32,false⟩,⟨7,371,1,true⟩]⟩
  | 54 => ⟨297,[]⟩
  | 55 => ⟨389,[⟨3,387,1,false⟩,⟨7,387,1,false⟩,⟨7,388,0,true⟩,⟨7,340,32,false⟩,⟨7,371,1,true⟩]⟩
  | 56 => ⟨389,[⟨7,376,0,false⟩,⟨7,376,0,true⟩,⟨7,364,8,false⟩,⟨7,371,1,true⟩]⟩
  | 57 => ⟨389,[⟨7,376,0,false⟩,⟨7,376,0,true⟩,⟨7,364,8,false⟩,⟨7,371,1,true⟩]⟩
  | 58 => ⟨297,[⟨3,295,1,false⟩,⟨7,295,1,false⟩,⟨7,296,0,true⟩,⟨7,74,148,false⟩]⟩
  | 59 => ⟨389,[⟨3,387,1,false⟩,⟨7,387,1,false⟩,⟨7,388,0,true⟩,⟨7,340,32,false⟩,⟨7,371,1,true⟩]⟩
  | 60 => ⟨297,[⟨3,295,1,false⟩,⟨7,295,1,false⟩,⟨7,296,0,true⟩,⟨7,74,148,false⟩]⟩
  | 61 => ⟨297,[⟨3,295,1,false⟩,⟨7,295,1,false⟩,⟨7,296,0,true⟩,⟨7,74,148,false⟩]⟩
  | 62 => ⟨389,[⟨3,387,1,false⟩,⟨7,387,1,false⟩,⟨7,388,0,true⟩,⟨7,340,32,false⟩,⟨7,371,1,true⟩]⟩
  | 63 => ⟨297,[⟨3,295,1,false⟩,⟨7,295,1,false⟩,⟨7,296,0,true⟩,⟨7,74,148,false⟩]⟩
  | 64 => ⟨297,[]⟩
  | 65 => ⟨324,[⟨7,311,0,false⟩,⟨7,287,24,true⟩,⟨7,323,0,false⟩,⟨7,322,1,true⟩,⟨3,322,1,true⟩]⟩
  | 66 => ⟨324,[⟨7,311,0,false⟩,⟨7,287,24,true⟩,⟨7,323,0,false⟩,⟨7,322,1,true⟩,⟨3,322,1,true⟩]⟩
  | 67 => ⟨297,[]⟩
  | 68 => ⟨324,[⟨7,311,0,false⟩,⟨7,287,24,true⟩,⟨7,323,0,false⟩,⟨7,322,1,true⟩,⟨3,322,1,true⟩]⟩
  | 69 => ⟨297,[]⟩
  | 70 => ⟨297,[]⟩
  | 71 => ⟨297,[]⟩
  | _ => ⟨0,[]⟩

def line (b depth trits : ℕ) : Form :=
  ⟨7570+294912*(2^depth*3^trits-b),294912*(2^depth*3^trits)⟩

def hop (c : Code) : Hop := ⟨line c.b c.depth c.trits, c.reverse, 15+c.depth, 15+c.depth⟩

def chain (j : ℕ) : Chain :=
  let D := route j
  ⟨line (2^j) (j+D.level) 0,15+(j+D.level),D.codes.map hop,15+(j+D.level)⟩

def Anchor (d : ℕ) := ∃ b ∈ [3,7,19,143,15783], (d+294912*b)%(294912*2^54)=7570

instance (d : ℕ) : Decidable (Anchor d) := by unfold Anchor; infer_instance

def Target (d : ℕ) := d%1179648=302482 ∧ Anchor d

def Safe (f x : Form) :=
  x.constant < 65536*f.constant ∧ x.slope ≤ 65536*f.slope ∧
  x.constant%1179648=302482 ∧ x.slope%1179648=0 ∧
  Anchor x.constant ∧ x.slope%(294912*2^54)=0

instance (f x : Form) : Decidable (Safe f x) := by unfold Safe; infer_instance

def Checked (j : ℕ) :=
  2 ≤ (route j).level ∧ (route j).level ≤ (rule j).limit ∧ (route j).level ≤ 389 ∧
  (chain j).hops.length ≤ 6 ∧ (chain j).Valid ∧
  ((chain j).hops.all fun t => decide (Safe (chain j).caller t.form)) = true

instance (j : ℕ) : Decidable (Checked j) := by unfold Checked; infer_instance

theorem checked (j : ℕ) (p : j<72) : Checked j := by
  interval_cases j <;> decide +kernel

variable {P : ℕ → Prop} {j k w v d : ℕ}

theorem earlier (p : j<72) : (route j).level ≤ (rule j).limit :=
  (checked j p).2.1

theorem short (p : j<72) : (chain j).hops.length ≤ 6 := (checked j p).2.2.2.1

theorem safe_at {f x : Form} (h : Safe f x) (z : ℕ) :
    Target (value x z) ∧ value x z < 65536 * value f z := by
  obtain ⟨a,b,c,d,⟨u,m,e⟩,g⟩:=h
  refine ⟨⟨mod_val x z _ _ c d,u,m,?_⟩,?_⟩
  · have q := mod_val x z (294912*2^54) _ rfl g
    rw [Nat.add_mod, q, ←Nat.add_mod, e]
  unfold value
  rw [Nat.mul_add,←Nat.mul_assoc]
  exact Nat.add_lt_add_of_lt_of_le a (Nat.mul_le_mul_right _ b)

def Call (j v d : ℕ) := ∃ z, v=value (chain j).caller z ∧
    ∃ t ∈ (chain j).hops, d=value t.form z

theorem bound (p : j<72) (t : Call j v d) : Target d ∧ d < 65536*v := by
  obtain ⟨z,rfl,h,m,rfl⟩:=t
  have ck := (checked j p).2.2.2.2.2
  exact safe_at (of_decide_eq_true (List.all_eq_true.mp ck h m)) z

theorem source (j n : ℕ) :
    value (chain j).caller n = addr j (route j).level (n+1) := by
  change value (line (2^j) (j+(route j).level) 0) n = _
  unfold line value addr
  dsimp
  rw [pow_add]
  simp only [mul_one]
  rw [Nat.mul_sub (2^j) _ 1, mul_one, Nat.mul_add (2^(route j).level), mul_one,
      Nat.mul_add (2^j)]
  have l := Nat.le_mul_of_pos_right (2^j) (Nat.two_pow_pos (route j).level)
  rw [show 2^j * (2^(route j).level * n) = 2^j*2^(route j).level*n by ring,
      show 294912 * (2^j * 2^(route j).level) * n =
        294912 * (2^j * 2^(route j).level * n) by ring]
  omega

theorem represent (j : ℕ) (l : (route j).level≤k) (o : w%2=1) :
    ∃ n, addr j k w = value (chain j).caller n := by
  obtain ⟨a,rfl⟩:=Nat.exists_eq_add_of_le l
  have p:=Nat.mul_pos (Nat.two_pow_pos a) (show 0<w by omega)
  refine ⟨2^a*w-1,?_⟩
  rw [source,Nat.sub_add_cancel p]
  unfold addr
  rw [pow_add,mul_assoc]

theorem solve (p : j<72) (l : (route j).level≤k) (o : w%2=1)
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (all : ∀ d, Call j (addr j k w) d → Q P d) : Q P (addr j k w) := by
  obtain ⟨n,e⟩:=represent j l o
  rw [e]
  exact AffineHelperChain.Chain.sound inv (checked j p).2.2.2.2.1 n
    (fun t m => all _ ⟨n,e,t,m,rfl⟩)

#print axioms checked
#print axioms earlier
#print axioms short
#print axioms bound
#print axioms solve
end CollatzConjecture.PowerHubPaths
