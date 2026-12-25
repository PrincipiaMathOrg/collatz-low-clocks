import Collatz.Community.Ledger.WalletContactTail

/-! Finite contact cutoff for the 1958 full-grade screen (lean-9feadf76c517, n-702499307c).

`Contact` is a bounded-clock orbit contact between the source `y+s*v` and a positive receiver
`n` in a fixed residue class mod `μ`, below the cap `c+t*v` (non-strict or strict). Above the
cutoff `(c+1)*6^h < v`, WalletContactTail.lift moves every contact to arbitrarily large members
of the same class of `v` modulo any `M > 0`. So a class that fails on a tail fails at EVERY member
above the cutoff (`fails_of_tail`, `fails_of_tail_strict`): no unquantified tail remains.

For `K = 3r+172`, `P = 2^(199+K+r) * 3^(2K+1000)`, every `v ≥ P` clears the cutoff for every cap
intercept `c < 2^41` and clock bound `h ≤ 225+K+r` (`cutoff`). This covers the native cap `2B(0)`
and the original upper cap `R(0) = 9 O(0) - 1`. Each class mod `P` has exactly one member in
`[P, 2P)` (`rep_mem`, `rep_mod`). The congruence `3^130 (Y(v)+112) = 2^199 (5+2^K V)` with
`Y(v) = 2416530168341 + 3^26 v` separates cofactor classes: two `v` that agree mod `2^(199+K+r)`
have `V` agreeing mod `2^r` (`cofactor_determined`).

NOT established here: the full-grade negative screen itself (n-1a10a2278b), which supplies the
tail failure as a hypothesis, and the count `2 binom(r-1, (r-1)/2)` (n-6b503fec5d). -/
namespace CollatzConjecture.ContactCutoffTailLift
open WalletContactTail (oddSteps)
set_option exponentiation.threshold 1000

/-- A contact within `h` clocks on both sides, with receiver `0 < n ≤ c+t*v`, `n ≡ ρ mod μ`. -/
def Contact (y s c t h μ ρ v : ℕ) : Prop :=
  ∃ i j n, i ≤ h ∧ j ≤ h ∧ 0 < n ∧ n % μ = ρ % μ ∧ n ≤ c+t*v ∧
    shortcutStep^[i] (y+s*v) = shortcutStep^[j] n

/-- The same with a strict cap `n < c+t*v`. -/
def StrictContact (y s c t h μ ρ v : ℕ) : Prop :=
  ∃ i j n, i ≤ h ∧ j ≤ h ∧ 0 < n ∧ n % μ = ρ % μ ∧ n < c+t*v ∧
    shortcutStep^[i] (y+s*v) = shortcutStep^[j] n

private theorem shift_mod (x d M : ℕ) : (x + d*M) % M = x % M := by
  simp [Nat.add_mul_mod_self_right]

/-- Above the cutoff a contact persists to arbitrarily large members of the class of `v` mod `M`. -/
theorem persists {y s c t h μ ρ M v : ℕ} (hM : 0 < M) (hμ : 0 < μ)
    (large : (c+1)*6^h < v) (hc : Contact y s c t h μ ρ v) (N : ℕ) :
    ∃ v', N ≤ v' ∧ v' % M = v % M ∧ Contact y s c t h μ ρ v' := by
  obtain ⟨i,j,n,hi,hj,pos,res,buy,hit⟩ := hc
  have l := WalletContactTail.lift hi hj hit buy large (M*μ*N)
  dsimp only at l
  obtain ⟨hit',buy',_⟩ := l
  set a := oddSteps i (y+s*v)
  set b := oddSteps j n
  refine ⟨v+2^i*3^b*(M*μ*N), ?_, ?_, i, j, n+2^j*3^a*s*(M*μ*N), hi, hj, by omega, ?_, buy', hit'⟩
  · have : 1 ≤ 2^i*3^b*(M*μ) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc N ≤ 2^i*3^b*(M*μ)*N := Nat.le_mul_of_pos_left N (by omega)
      _ ≤ v+2^i*3^b*(M*μ*N) := by rw [show 2^i*3^b*(M*μ*N)=2^i*3^b*(M*μ)*N by ring]; omega
  · rw [show 2^i*3^b*(M*μ*N)=(2^i*3^b*μ*N)*M by ring, shift_mod]
  · rw [show 2^j*3^a*s*(M*μ*N)=(2^j*3^a*s*M*N)*μ by ring, shift_mod, res]

/-- Strict version: a strict contact also persists, strictly. -/
theorem persists_strict {y s c t h μ ρ M v : ℕ} (hM : 0 < M) (hμ : 0 < μ)
    (large : (c+1)*6^h < v) (hc : StrictContact y s c t h μ ρ v) (N : ℕ) :
    ∃ v', N ≤ v' ∧ v' % M = v % M ∧ StrictContact y s c t h μ ρ v' := by
  obtain ⟨i,j,n,hi,hj,pos,res,buy,hit⟩ := hc
  have l := WalletContactTail.lift hi hj hit buy.le large (M*μ*N)
  dsimp only at l
  obtain ⟨hit',_,st⟩ := l
  set a := oddSteps i (y+s*v)
  set b := oddSteps j n
  refine ⟨v+2^i*3^b*(M*μ*N), ?_, ?_, i, j, n+2^j*3^a*s*(M*μ*N), hi, hj, by omega, ?_, st buy, hit'⟩
  · have : 1 ≤ 2^i*3^b*(M*μ) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc N ≤ 2^i*3^b*(M*μ)*N := Nat.le_mul_of_pos_left N (by omega)
      _ ≤ v+2^i*3^b*(M*μ*N) := by rw [show 2^i*3^b*(M*μ*N)=2^i*3^b*(M*μ)*N by ring]; omega
  · rw [show 2^i*3^b*(M*μ*N)=(2^i*3^b*μ*N)*M by ring, shift_mod]
  · rw [show 2^j*3^a*s*(M*μ*N)=(2^j*3^a*s*M*N)*μ by ring, shift_mod, res]

/-- Tail failure on the class of `v` mod `M` gives failure at `v` itself above the cutoff. -/
theorem fails_of_tail {y s c t h μ ρ M v : ℕ} (hM : 0 < M) (hμ : 0 < μ)
    (large : (c+1)*6^h < v)
    (tail : ∃ N, ∀ v', N ≤ v' → v' % M = v % M → ¬Contact y s c t h μ ρ v') :
    ¬Contact y s c t h μ ρ v := by
  intro hc
  obtain ⟨N,hN⟩ := tail
  obtain ⟨v',le,md,hc'⟩ := persists hM hμ large hc N
  exact hN v' le md hc'

theorem fails_of_tail_strict {y s c t h μ ρ M v : ℕ} (hM : 0 < M) (hμ : 0 < μ)
    (large : (c+1)*6^h < v)
    (tail : ∃ N, ∀ v', N ≤ v' → v' % M = v % M → ¬StrictContact y s c t h μ ρ v') :
    ¬StrictContact y s c t h μ ρ v := by
  intro hc
  obtain ⟨N,hN⟩ := tail
  obtain ⟨v',le,md,hc'⟩ := persists_strict hM hμ large hc N
  exact hN v' le md hc'

/-- The physical modulus `P = 2^(199+K+r) * 3^(2K+1000)` with `K = 3r+172`. -/
def P (r : ℕ) : ℕ := 2^(199+(3*r+172)+r) * 3^(2*(3*r+172)+1000)

theorem P_pos (r : ℕ) : 0 < P r := by unfold P; positivity

/-- Every `v ≥ P r` clears the contact cutoff for any cap intercept `c < 2^41` and any clock
bound `h ≤ 225+K+r`: both the native (`h = 199+K+r`, `c = 2B(0)`) and original
(`h = 225+K+r`, `c = R(0)`) screens. -/
theorem cutoff {r c h v : ℕ} (hc : c < 2^41) (hh : h ≤ 225+(3*r+172)+r) (hv : P r ≤ v) :
    (c+1)*6^h < v := by
  have h6 : 6^h ≤ 6^(397+4*r) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have split : 6^(397+4*r) = 2^(371+4*r)*2^26*3^(397+4*r) := by
    rw [show (6:ℕ)=2*3 by norm_num, mul_pow, show 397+4*r=(371+4*r)+26 by omega, pow_add]
  have key : (c+1)*2^26 < 3^(947+2*r) :=
    calc (c+1)*2^26 ≤ 2^41*2^26 := Nat.mul_le_mul_right _ hc
      _ < 3^947 := by norm_num
      _ ≤ 3^(947+2*r) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hP : P r = 2^(371+4*r)*3^(397+4*r)*3^(947+2*r) := by
    unfold P
    rw [show 199+(3*r+172)+r=371+4*r by omega, show 2*(3*r+172)+1000=(397+4*r)+(947+2*r) by omega,
      pow_add 3 (397+4*r) (947+2*r), Nat.mul_assoc]
  have pos : 0 < 2^(371+4*r)*3^(397+4*r) := by positivity
  calc (c+1)*6^h ≤ (c+1)*6^(397+4*r) := Nat.mul_le_mul_left _ h6
    _ = 2^(371+4*r)*3^(397+4*r)*((c+1)*2^26) := by rw [split]; ring
    _ < 2^(371+4*r)*3^(397+4*r)*3^(947+2*r) := Nat.mul_lt_mul_of_pos_left key pos
    _ = P r := hP.symm
    _ ≤ v := hv

/-- Both cap intercepts of n-702499307c are below `2^41`. -/
theorem caps_small : 2*31006714834 < 2^41 ∧ 9*139530216754-1 < 2^41 := by norm_num

/-- The member of the class of `x` mod `P r` in `[P r, 2 P r)`. -/
def rep (r x : ℕ) : ℕ := P r + x % P r

theorem rep_mem (r x : ℕ) : P r ≤ rep r x ∧ rep r x < 2*P r := by
  have := Nat.mod_lt x (P_pos r)
  unfold rep; omega

theorem rep_mod (r x : ℕ) : rep r x % P r = x % P r := by
  unfold rep; rw [Nat.add_mod_left, Nat.mod_mod]

/-- Distinct classes mod `P r` have distinct representatives. -/
theorem rep_inj {r x x' : ℕ} (h : rep r x = rep r x') : x % P r = x' % P r := by
  unfold rep at h; omega

/-- `Y(v) = 2416530168341 + 3^26 v`. -/
def Y (v : ℕ) : ℕ := 2416530168341 + 3^26*v

/-- The congruence identification is injective on cofactor classes: if two physical `v` agree
mod `2^(199+K+r)` then their cofactors agree mod `2^r`. -/
theorem cofactor_determined {K r v v' V V' : ℕ}
    (e : 3^130*(Y v+112) = 2^199*(5+2^K*V)) (e' : 3^130*(Y v'+112) = 2^199*(5+2^K*V'))
    (same : v % 2^(199+K+r) = v' % 2^(199+K+r)) : V % 2^r = V' % 2^r := by
  have h1 : v ≡ v' [MOD 2^(199+K+r)] := same
  have h2 : 3^130*(Y v+112) ≡ 3^130*(Y v'+112) [MOD 2^(199+K+r)] := by
    unfold Y
    exact (((h1.mul_left (3^26)).add_left 2416530168341).add_right 112).mul_left _
  rw [e, e'] at h2
  have h3 : 2^199*5 + 2^(199+K)*V ≡ 2^199*5 + 2^(199+K)*V' [MOD 2^(199+K+r)] := by
    rw [pow_add 2 199 K]
    convert h2 using 1 <;> ring
  have h4 := Nat.ModEq.add_left_cancel' _ h3
  rw [pow_add 2 (199+K) r] at h4
  exact Nat.ModEq.mul_left_cancel' (by positivity) h4

/-- The three bounded tests of n-702499307c at one representative `v ≥ P r`: native source
`Y(v)` against `0 < n ≤ 2B(v)` within `199+K+r` clocks; original source `R(v) = 9 O(v) - 1`
against `0 < n ≤ 2B(v)`; and `R(v)` against the strict upper row `n ≡ 3329 mod 5184`,
`n < R(v)`, both within `225+K+r` clocks. Tail failure of each test on the class of `v` mod `P r`
(the content of the full-grade screen n-1a10a2278b, an explicit hypothesis here) gives failure
at `v` itself. -/
theorem screen_rep {r v : ℕ} (hv : P r ≤ v)
    (native : ∃ N, ∀ v', N ≤ v' → v' % P r = v % P r →
      ¬Contact 2416530168341 (3^26) (2*31006714834) (2*32614907904) (199+(3*r+172)+r) 1 0 v')
    (lower : ∃ N, ∀ v', N ≤ v' → v' % P r = v % P r →
      ¬Contact (9*139530216754-1) (9*146767085568) (2*31006714834) (2*32614907904)
        (225+(3*r+172)+r) 1 0 v')
    (upper : ∃ N, ∀ v', N ≤ v' → v' % P r = v % P r →
      ¬StrictContact (9*139530216754-1) (9*146767085568) (9*139530216754-1) (9*146767085568)
        (225+(3*r+172)+r) 5184 3329 v') :
    ¬Contact 2416530168341 (3^26) (2*31006714834) (2*32614907904) (199+(3*r+172)+r) 1 0 v ∧
    ¬Contact (9*139530216754-1) (9*146767085568) (2*31006714834) (2*32614907904)
      (225+(3*r+172)+r) 1 0 v ∧
    ¬StrictContact (9*139530216754-1) (9*146767085568) (9*139530216754-1) (9*146767085568)
      (225+(3*r+172)+r) 5184 3329 v :=
  ⟨fails_of_tail (P_pos r) Nat.one_pos (cutoff (by norm_num) (by omega) hv) native,
   fails_of_tail (P_pos r) Nat.one_pos (cutoff (by norm_num) (by omega) hv) lower,
   fails_of_tail_strict (P_pos r) (by norm_num) (cutoff (by norm_num) (by omega) hv) upper⟩

#print axioms screen_rep
#print axioms persists
#print axioms fails_of_tail
#print axioms fails_of_tail_strict
#print axioms cutoff
#print axioms rep_inj
#print axioms cofactor_determined
end CollatzConjecture.ContactCutoffTailLift
