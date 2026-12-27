import Collatz.Community.Ledger.Row314JointCheapData00

/-! Class2 helper v=582+729w, A=-23 (n-880145511b, source n-31ae6b5127).
C(w)=33*2^1132*(1+81*(863022+4782969*v))-361024718 and e(w)=(2^34*C-2903482436905139290)/3^23.
Uniformly in w: e = e(0)+99*2^1166*w and C = C(0)+11*3^25*2^1132*w, so every clock below
2^1132 transports by shortcutIterate_add_pow. The contacts, residues, size order, the
83-step parity pattern and the book729_212[0] form congruence hold for every w.
Gate membership and Paid semantics are not claimed here. -/
namespace CollatzConjecture.Class2V582Helper
set_option exponentiation.threshold 4096
set_option maxRecDepth 100000

def C (w : ℕ) : ℕ := 33*2^1132*(1+81*(863022+4782969*(582+729*w)))-361024718
def e (w : ℕ) : ℕ := (2^34*C w-2903482436905139290)/3^23

local notation "T" => shortcutStep

theorem C_lin (w : ℕ) : C w = C 0 + 2^84*(2^1048*11*3^25*w) := by
  have h : 33*2^1132*(1+81*(863022+4782969*(582+729*w))) =
      33*2^1132*(1+81*(863022+4782969*(582+729*0))) + 2^84*(2^1048*11*3^25*w) := by ring
  change _ = 33*2^1132*(1+81*(863022+4782969*(582+729*0)))-361024718 + _
  rw [show C w = 33*2^1132*(1+81*(863022+4782969*(582+729*w)))-361024718 from rfl, h,
    Nat.sub_add_comm (by norm_num)]

theorem e_lin (w : ℕ) : e w = e 0 + 2^118*(99*2^1048*w) := by
  have hk : 2903482436905139290 ≤ 2^34*C 0 := by decide +kernel
  rw [show e w = (2^34*C w-2903482436905139290)/3^23 from rfl, C_lin, mul_add,
    Nat.sub_add_comm hk,
    show 2^34*(2^84*(2^1048*11*3^25*w)) = 3^23*(2^118*(99*2^1048*w)) by ring,
    Nat.add_mul_div_left _ _ (by positivity)]
  rfl

theorem contact_118_84 (w : ℕ) : T^[118] (e w) = T^[84] (C w) := by
  have b : T^[118] (e 0) = T^[84] (C 0) := by decide +kernel
  have s1 : shortcutSlope 118 (e 0) = 3^71 := by decide +kernel
  have s2 : shortcutSlope 84 (C 0) = 3^48 := by decide +kernel
  rw [e_lin, C_lin, shortcutIterate_add_pow, shortcutIterate_add_pow, b, s1, s2]
  ring

theorem contact_83_49 (w : ℕ) : T^[83] (e w) = T^[49] (C w) := by
  have b : T^[83] (e 0) = T^[49] (C 0) := by decide +kernel
  have s1 : shortcutSlope 83 (e 0) = 3^36 := by decide +kernel
  have s2 : shortcutSlope 49 (C 0) = 3^13 := by decide +kernel
  rw [e_lin, C_lin, show 2^118*(99*2^1048*w) = 2^83*(99*2^1083*w) by ring,
    show 2^84*(2^1048*11*3^25*w) = 2^49*(2^1083*11*3^25*w) by ring,
    shortcutIterate_add_pow, shortcutIterate_add_pow, b, s1, s2]
  ring

theorem contact_upper (w : ℕ) : T^[118] (9*e w-1) = T^[84] (9*C w-1) := by
  have b : T^[118] (9*e 0-1) = T^[84] (9*C 0-1) := by decide +kernel
  have s1 : shortcutSlope 118 (9*e 0-1) = 3^59 := by decide +kernel
  have s2 : shortcutSlope 84 (9*C 0-1) = 3^36 := by decide +kernel
  have h9e : 1 ≤ 9*e 0 := by decide +kernel
  have h9C : 1 ≤ 9*C 0 := by decide +kernel
  have l1 : 9*e w-1 = 9*e 0-1 + 2^118*(9*99*2^1048*w) := by
    rw [e_lin, mul_add, Nat.sub_add_comm h9e]; ring
  have l2 : 9*C w-1 = 9*C 0-1 + 2^84*(9*2^1048*11*3^25*w) := by
    rw [C_lin, mul_add, Nat.sub_add_comm h9C]; ring
  rw [l1, l2, shortcutIterate_add_pow, shortcutIterate_add_pow, b, s1, s2]
  ring

theorem e_mod {m : ℕ} (hm : m ∣ 99*2^1166) (w : ℕ) : e w % m = e 0 % m := by
  obtain ⟨c,hc⟩ := hm
  rw [e_lin, show 2^118*(99*2^1048*w) = (99*2^1166)*w by ring, hc, mul_assoc,
    Nat.add_mul_mod_self_left]

theorem residues (w : ℕ) :
    e w % 2304 = 2098 ∧ e w % 9 = 1 ∧ e w % (9*2^19) = 773938 := by
  refine ⟨?_,?_,?_⟩
  · rw [e_mod (by norm_num)]; decide +kernel
  · rw [e_mod (by norm_num)]; decide +kernel
  · rw [e_mod (by norm_num)]; decide +kernel

theorem gate_form (w : ℕ) :
    let g := Row314JointCheap.book729_212[0]'(by decide)
    e w % g.form.slope = g.form.constant % g.form.slope := by
  show e w % 18874368 = 24366898 % 18874368
  rw [e_mod (by norm_num)]; decide +kernel

theorem between (w : ℕ) : 0 < e w ∧ e w < C w := by
  have l1 : e w = e 0 + 99*2^1166*w := by rw [e_lin]; ring
  have l2 : C w = C 0 + 11*3^25*2^1132*w := by rw [C_lin]; ring
  have p : 0 < e 0 := by decide +kernel
  have q : e 0 < C 0 := by decide +kernel
  have r : 99*2^1166 ≤ 11*3^25*2^1132 := by norm_num
  rw [l1, l2]
  exact ⟨by omega, Nat.add_lt_add_of_lt_of_le q (Nat.mul_le_mul_right w r)⟩

/-- Parities of k steps read as a binary number, first step most significant. -/
def pat : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | k+1, n, acc => pat k (T n) (2*acc+n%2)

theorem pat_add_pow (k r t acc : ℕ) : pat k (r+2^k*t) acc = pat k r acc := by
  induction k generalizing r t acc with
  | zero => rfl
  | succ k ih =>
    have s := shortcutIterate_add_pow 1 r (2^k*t)
    simp only [Function.iterate_one, pow_one] at s
    have par : (r+2^(k+1)*t)%2 = r%2 := by
      rw [show r+2^(k+1)*t = r+2*(2^k*t) by ring]; omega
    show pat k (T (r+2^(k+1)*t)) (2*acc+(r+2^(k+1)*t)%2) = pat k (T r) (2*acc+r%2)
    rw [par, show r+2^(k+1)*t = r+2*(2^k*t) by ring, s,
      show shortcutSlope 1 r*(2^k*t) = 2^k*(shortcutSlope 1 r*t) by ring, ih]

theorem pattern (w : ℕ) : pat 83 (e w) 0 = 3364040206646259396937729 := by
  rw [e_lin, show 2^118*(99*2^1048*w) = 2^83*(99*2^1083*w) by ring, pat_add_pow]
  decide +kernel

#print axioms contact_118_84
#print axioms contact_83_49
#print axioms contact_upper
#print axioms residues
#print axioms gate_form
#print axioms between
#print axioms pattern
end CollatzConjecture.Class2V582Helper
