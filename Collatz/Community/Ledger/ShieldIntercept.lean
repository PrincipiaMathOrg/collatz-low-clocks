import Mathlib

/- Shield intercept stage (lean-0906d98fb6c4, n-124644f39b).
   Concrete slope/intercept algebra for donor C(z)=424+576*k*z and
   buyer B(z)=B0+288*s*z at clocks p=6+v2(k)+L, q=5+v2(s)+L,
   building on the abstract ShieldLiftMerge stage (landed
   394c48cdd605404bb11e152bb9ccadd3).  The word-realization
   hypothesis T^p(C(a)) = f_p + slope*a with
   f_p = (3^op*424+c_u)/2^p enters explicitly; tree enumeration
   and absorption/rho analysis are NOT formalized here, and Monte
   Carlo evidence is not proof. -/

namespace Collatz.Community.Ledger.ShieldIntercept

/-- Affine state in the class parameter. -/
def affine (intercept coeff : ℚ) (a : ℕ) : ℚ :=
  intercept + coeff * a

/-- Donor slope: with `k = 2^vk * ok` and clock `p = 6 + vk + L`,
the slope `3^op * 576 * k / 2^p` simplifies to
`9 * ok * 3^op / 2^L` (576 = 64 * 9). -/
theorem donor_slope {k ok vk op L : ℕ} (hk : k = 2 ^ vk * ok) :
    (3 : ℚ) ^ op * 576 * k / 2 ^ (6 + vk + L)
      = 9 * ok * 3 ^ op / 2 ^ L := by
  rw [hk]
  have h2 : (2 : ℚ) ^ (6 + vk + L) = 64 * 2 ^ vk * 2 ^ L := by
    rw [pow_add, pow_add]
    norm_num
  rw [h2]
  field_simp
  push_cast
  ring

/-- Buyer slope: with `s = 2^vs * os` and clock `q = 5 + vs + L`,
the slope `3^oq * 288 * s / 2^q` simplifies to
`9 * os * 3^oq / 2^L` (288 = 32 * 9). -/
theorem buyer_slope {s os vs oq L : ℕ} (hs : s = 2 ^ vs * os) :
    (3 : ℚ) ^ oq * 288 * s / 2 ^ (5 + vs + L)
      = 9 * os * 3 ^ oq / 2 ^ L := by
  rw [hs]
  have h2 : (2 : ℚ) ^ (5 + vs + L) = 32 * 2 ^ vs * 2 ^ L := by
    rw [pow_add, pow_add]
    norm_num
  rw [h2]
  field_simp
  push_cast
  ring

/-- Upper-arm donor slope is nine times the donor slope:
`81 * ok * 3^orr / 2^L`. -/
theorem upper_donor_slope {k ok vk orr L : ℕ} (hk : k = 2 ^ vk * ok) :
    9 * ((3 : ℚ) ^ orr * 576 * k / 2 ^ (6 + vk + L))
      = 81 * ok * 3 ^ orr / 2 ^ L := by
  rw [donor_slope hk]
  ring

/-- Donor intercept `f_p(u) = (3^op * 424 + c_u) / 2^p`. -/
def donorIntercept (op p : ℕ) (c : ℚ) : ℚ :=
  (3 ^ op * 424 + c) / 2 ^ p

/-- Buyer intercept `g_q(v) = (3^oq * B0 + c_v) / 2^q`. -/
def buyerIntercept (oq q B0 : ℕ) (c : ℚ) : ℚ :=
  (3 ^ oq * B0 + c) / 2 ^ q

/-- Coefficient equality when `os = ok * 3^d` and `op = oq + d`. -/
theorem coeff_eq {ok os op oq d L : ℕ}
    (hos : os = ok * 3 ^ d) (hop : op = oq + d) :
    (9 : ℚ) * ok * 3 ^ op / 2 ^ L = 9 * os * 3 ^ oq / 2 ^ L := by
  rw [hos, hop, pow_add]
  push_cast
  ring

/-- Merge criterion: under the odd-part ratio and odd-count
difference, donor and buyer affine states merge at class `a`
iff their intercepts agree, independently of `a`. -/
theorem merge_iff_intercept_eq {f g : ℚ} {ok os op oq d L a : ℕ}
    (hos : os = ok * 3 ^ d) (hop : op = oq + d) :
    affine f (9 * ok * 3 ^ op / 2 ^ L) a
        = affine g (9 * os * 3 ^ oq / 2 ^ L) a
      ↔ f = g := by
  rw [coeff_eq hos hop]
  unfold affine
  constructor
  · intro h
    linarith
  · intro h
    rw [h]

/-- Odd branch of the intercept process: applying the odd
Collatz step to an affine state sends intercept `f` to
`(3f+1)/2` and coefficient `coeff` to `3*coeff/2`. -/
theorem affine_odd_branch (f coeff : ℚ) (a : ℕ) :
    affine ((3 * f + 1) / 2) (3 * coeff / 2) a
      = (3 * affine f coeff a + 1) / 2 := by
  unfold affine
  push_cast
  ring

/-- Even branch: intercept `f` to `f/2`, coefficient halved. -/
theorem affine_even_branch (f coeff : ℚ) (a : ℕ) :
    affine (f / 2) (coeff / 2) a = affine f coeff a / 2 := by
  unfold affine
  push_cast
  ring

/-- The accelerated Collatz step on naturals. -/
def T (n : ℕ) : ℕ := if Odd n then (3 * n + 1) / 2 else n / 2

theorem T_odd {n : ℕ} (h : Odd n) : T n = (3 * n + 1) / 2 := by
  unfold T
  rw [if_pos h]

theorem T_even {n : ℕ} (h : ¬ Odd n) : T n = n / 2 := by
  unfold T
  rw [if_neg h]

/-- Diagonal absorption: merged states stay merged under any
number of common steps, so a merge flag persists to all higher
levels once the states and odd-count difference agree. -/
theorem merge_absorbing {x y : ℕ} (h : x = y) (n : ℕ) :
    T^[n] x = T^[n] y := by
  rw [h]

/-- Lift parity flip, concrete form: the donor lift increment
`9 * ok * 3^op` is odd when `ok` is odd, so the lift flips the
donor parity; likewise the buyer and upper-arm increments. -/
theorem lift_increment_odd {c o e : ℕ} (hc : Odd c) (ho : Odd o) :
    Odd (c * o * 3 ^ e) :=
  (hc.mul ho).mul (Odd.pow ⟨1, by ring⟩)

end Collatz.Community.Ledger.ShieldIntercept
