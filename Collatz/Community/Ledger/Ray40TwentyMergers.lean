import Collatz.Community.Ledger.Ray40IntervalGeometry
import Collatz.Community.Ledger.OriginalPaidRayResidual

/-! # Twenty-one whole-class ray-40 ordinary mergers at the original buyer (n-bb90075df1)

On the ray-40 chart `x = terminal v = 1 + 4^k w` (`k > 0`), put `q = 3^k w`. The landed
`Ray40IntervalGeometry.deep_endpoints` sends `buyer v` and `9 buyer v - 1` to `1 + q` and `2 + 3q` at
clock `33 + 2k`. The 21 affine tails of @kelvinleung's n-bb90075df1 (the `j = 7, r = 49` row is the
control of n-eb8d26ea04) join those two endpoints after `j` more steps on the class `q ≡ r (mod 2^j)`.

* `tail_j_r`: the affine tail identities (`decide +kernel` on the base point and slope).
* `merged_of_tail`: a tail on `q ≡ r (mod 2^j)` gives `OriginalPaidRayResidual.Merged (buyer v)`, with the
  explicit clock `33 + 2k + j` (`merge_clock`).
* `merged_j_r`: the 21 row statements, for every `k > 0`, `v`, `w` on the class.
* `cofinal_j_r`: for every `N` there are `v ≥ N` and odd `w` with `terminal v = 1 + 4^4240 w` (exact depth
  8480 chart) whose buyer is `Merged`, from the listed CRT bases `w₀` (`w = w₀ + 2^j·31381059609·N`).

The classes cover `29/512` of odd `q`. Nothing here is a universal merger statement. -/

namespace CollatzConjecture.Ray40TwentyMergers
open Function
open Ray40IntervalGeometry (buyer terminal deep_endpoints)
open OriginalPaidRayResidual (Merged)

set_option maxHeartbeats 2000000

/-- The affine tail of n-bb90075df1. -/
theorem affine_tail (clock r L S : ℕ)
    (left : shortcutStep^[clock] (1+r)=L)
    (right : shortcutStep^[clock] (2+3*r)=L)
    (ls : shortcutSlope clock (1+r)=S)
    (rs : 3*shortcutSlope clock (2+3*r)=S) (u : ℕ) :
    shortcutStep^[clock] (1+(r+2^clock*u))=L+S*u ∧
    shortcutStep^[clock] (2+3*(r+2^clock*u))=L+S*u := by
  constructor
  · rw [show 1+(r+2^clock*u)=(1+r)+2^clock*u by ac_rfl,
      shortcutIterate_add_pow,left,ls]
  · rw [show 2+3*(r+2^clock*u)=(2+3*r)+2^clock*(3*u) by ring,
      shortcutIterate_add_pow,right,←rs]
    ac_rfl

/-- Explicit clock: a tail on `3^k w ≡ r (mod 2^j)` joins the two original arms at `33 + 2k + j`. -/
theorem merge_clock {k v w j r L S : ℕ} (pos : 0 < k) (addr : terminal v = 1+4^k*w)
    (tail : ∀ u, shortcutStep^[j] (1+(r+2^j*u)) = L+S*u ∧ shortcutStep^[j] (2+3*(r+2^j*u)) = L+S*u)
    (cls : 3^k*w % 2^j = r) :
    shortcutStep^[33+2*k+j] (buyer v) = shortcutStep^[33+2*k+j] (9*buyer v-1) := by
  obtain ⟨lo, hi⟩ := deep_endpoints pos addr
  have hi' : shortcutStep^[33+2*k] (9*buyer v-1) = 2+3*(3^k*w) := by
    rw [hi]
    ring
  generalize hq : 3^k*w = q at lo hi' cls
  have split := Nat.mod_add_div q (2^j)
  rw [cls] at split
  obtain ⟨t1, t2⟩ := tail (q/2^j)
  rw [split] at t1 t2
  rw [show 33+2*k+j = j+(33+2*k) by omega, iterate_add_apply shortcutStep j (33+2*k),
    iterate_add_apply shortcutStep j (33+2*k), lo, hi', t1, t2]

theorem merged_of_tail {k v w j r L S : ℕ} (pos : 0 < k) (addr : terminal v = 1+4^k*w)
    (tail : ∀ u, shortcutStep^[j] (1+(r+2^j*u)) = L+S*u ∧ shortcutStep^[j] (2+3*(r+2^j*u)) = L+S*u)
    (cls : 3^k*w % 2^j = r) : Merged (buyer v) :=
  ⟨33+2*k+j, merge_clock pos addr tail cls⟩

/-- The exact depth-`2K` chart through a CRT base `w₀` (used at `K = 4240`). -/
theorem cofinal_chart {K j r w0 : ℕ} (crt4 : 4^K*w0 % 31381059609 = 8938342107)
    (crt3 : 3^K*w0 % 2^j = r) (N : ℕ) :
    terminal ((4^K*w0)/31381059609 + 4^K*2^j*N) = 1+4^K*(w0+2^j*31381059609*N) ∧
    3^K*(w0+2^j*31381059609*N) % 2^j = r := by
  constructor
  · have h := Nat.mod_add_div (4^K*w0) 31381059609
    rw [crt4] at h
    show 8938342108+31381059609*((4^K*w0)/31381059609 + 4^K*2^j*N) = _
    generalize 4^K = P at h ⊢
    generalize P*w0/31381059609 = D at h ⊢
    rw [show P*(w0+2^j*31381059609*N) = P*w0 + 31381059609*(P*2^j*N) by ring, ← h]
    ring
  · generalize 3^K = Q at crt3 ⊢
    rw [show Q*(w0+2^j*31381059609*N) = Q*w0 + 2^j*(Q*31381059609*N) by ring,
      Nat.add_mul_mod_self_left, crt3]

theorem row_cofinal {K j r L S w0 : ℕ} (hK : 0 < K) (hj : 0 < j)
    (tail : ∀ u, shortcutStep^[j] (1+(r+2^j*u)) = L+S*u ∧ shortcutStep^[j] (2+3*(r+2^j*u)) = L+S*u)
    (crt4 : 4^K*w0 % 31381059609 = 8938342107) (crt3 : 3^K*w0 % 2^j = r)
    (odd : w0 % 2 = 1) (N : ℕ) :
    ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^K*w ∧ Merged (buyer v) := by
  obtain ⟨c1, c2⟩ := cofinal_chart crt4 crt3 N
  refine ⟨(4^K*w0)/31381059609 + 4^K*2^j*N, w0+2^j*31381059609*N, ?_, ?_, c1,
    merged_of_tail hK c1 tail c2⟩
  · have hp : 0 < 4^K*2^j := by positivity
    have := Nat.le_mul_of_pos_left N hp
    generalize 4^K*2^j*N = M at this ⊢
    generalize 4^K*w0/31381059609 = D
    omega
  · obtain ⟨i, rfl⟩ : ∃ i, j = i+1 := ⟨j-1, by omega⟩
    rw [show 2^(i+1)*31381059609*N = 2*(2^i*31381059609*N) by ring]
    omega

theorem tail_7_49 (u : ℕ) :
    shortcutStep^[7] (1+(49+2^7*u))=11+27*u ∧ shortcutStep^[7] (2+3*(49+2^7*u))=11+27*u :=
  affine_tail 7 49 11 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) u

theorem merged_7_49 {k v w : ℕ} (pos : 0 < k) (addr : terminal v = 1+4^k*w) (cls : 3^k*w % 2^7 = 49) :
    Merged (buyer v) :=
  merged_of_tail pos addr tail_7_49 cls

theorem cofinal_7_49 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧ Merged (buyer v) :=
  row_cofinal (K := 4240) (by decide) (by decide) tail_7_49 (w0 := 1293550826481) (by decide +kernel) (by decide +kernel) (by decide) N

theorem tail_8_145 (u : ℕ) :
    shortcutStep^[8] (1+(145+2^8*u))=47+81*u ∧ shortcutStep^[8] (2+3*(145+2^8*u))=47+81*u :=
  affine_tail 8 145 47 81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) u

theorem merged_8_145 {k v w : ℕ} (pos : 0 < k) (addr : terminal v = 1+4^k*w) (cls : 3^k*w % 2^8 = 145) :
    Merged (buyer v) :=
  merged_of_tail pos addr tail_8_145 cls

theorem cofinal_8_145 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧ Merged (buyer v) :=
  row_cofinal (K := 4240) (by decide) (by decide) tail_8_145 (w0 := 4306132548945) (by decide +kernel) (by decide +kernel) (by decide) N

theorem tail_9_65 (u : ℕ) :
    shortcutStep^[9] (1+(65+2^9*u))=11+81*u ∧ shortcutStep^[9] (2+3*(65+2^9*u))=11+81*u :=
  affine_tail 9 65 11 81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) u

theorem merged_9_65 {k v w : ℕ} (pos : 0 < k) (addr : terminal v = 1+4^k*w) (cls : 3^k*w % 2^9 = 65) :
    Merged (buyer v) :=
  merged_of_tail pos addr tail_9_65 cls

theorem cofinal_9_65 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧ Merged (buyer v) :=
  row_cofinal (K := 4240) (by decide) (by decide) tail_9_65 (w0 := 13845974670081) (by decide +kernel) (by decide +kernel) (by decide) N

theorem tail_9_209 (u : ℕ) :
    shortcutStep^[9] (1+(209+2^9*u))=101+243*u ∧ shortcutStep^[9] (2+3*(209+2^9*u))=101+243*u :=
  affine_tail 9 209 101 243 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) u

theorem merged_9_209 {k v w : ℕ} (pos : 0 < k) (addr : terminal v = 1+4^k*w) (cls : 3^k*w % 2^9 = 209) :
    Merged (buyer v) :=
  merged_of_tail pos addr tail_9_209 cls

theorem cofinal_9_209 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧ Merged (buyer v) :=
  row_cofinal (K := 4240) (by decide) (by decide) tail_9_209 (w0 := 6314520363921) (by decide +kernel) (by decide +kernel) (by decide) N

theorem tail_9_293 (u : ℕ) :
    shortcutStep^[9] (1+(293+2^9*u))=47+81*u ∧ shortcutStep^[9] (2+3*(293+2^9*u))=47+81*u :=
  affine_tail 9 293 47 81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) u

theorem merged_9_293 {k v w : ℕ} (pos : 0 < k) (addr : terminal v = 1+4^k*w) (cls : 3^k*w % 2^9 = 293) :
    Merged (buyer v) :=
  merged_of_tail pos addr tail_9_293 cls

theorem cofinal_9_293 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧ Merged (buyer v) :=
  row_cofinal (K := 4240) (by decide) (by decide) tail_9_293 (w0 := 9954723278565) (by decide +kernel) (by decide +kernel) (by decide) N

theorem tail_10_157 (u : ℕ) :
    shortcutStep^[10] (1+(157+2^10*u))=38+243*u ∧ shortcutStep^[10] (2+3*(157+2^10*u))=38+243*u :=
  affine_tail 10 157 38 243 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) u

theorem merged_10_157 {k v w : ℕ} (pos : 0 < k) (addr : terminal v = 1+4^k*w) (cls : 3^k*w % 2^10 = 157) :
    Merged (buyer v) :=
  merged_of_tail pos addr tail_10_157 cls

theorem cofinal_10_157 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧ Merged (buyer v) :=
  row_cofinal (K := 4240) (by decide) (by decide) tail_10_157 (w0 := 11712062616669) (by decide +kernel) (by decide +kernel) (by decide) N

theorem tail_10_193 (u : ℕ) :
    shortcutStep^[10] (1+(193+2^10*u))=47+243*u ∧ shortcutStep^[10] (2+3*(193+2^10*u))=47+243*u :=
  affine_tail 10 193 47 243 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) u

theorem merged_10_193 {k v w : ℕ} (pos : 0 < k) (addr : terminal v = 1+4^k*w) (cls : 3^k*w % 2^10 = 193) :
    Merged (buyer v) :=
  merged_of_tail pos addr tail_10_193 cls

theorem cofinal_10_193 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧ Merged (buyer v) :=
  row_cofinal (K := 4240) (by decide) (by decide) tail_10_193 (w0 := 17862750300033) (by decide +kernel) (by decide +kernel) (by decide) N

theorem tail_10_421 (u : ℕ) :
    shortcutStep^[10] (1+(421+2^10*u))=101+243*u ∧ shortcutStep^[10] (2+3*(421+2^10*u))=101+243*u :=
  affine_tail 10 421 101 243 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) u

theorem merged_10_421 {k v w : ℕ} (pos : 0 < k) (addr : terminal v = 1+4^k*w) (cls : 3^k*w % 2^10 = 421) :
    Merged (buyer v) :=
  merged_of_tail pos addr tail_10_421 cls

theorem cofinal_10_421 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧ Merged (buyer v) :=
  row_cofinal (K := 4240) (by decide) (by decide) tail_10_421 (w0 := 13971498908517) (by decide +kernel) (by decide +kernel) (by decide) N

theorem tail_10_473 (u : ℕ) :
    shortcutStep^[10] (1+(473+2^10*u))=38+81*u ∧ shortcutStep^[10] (2+3*(473+2^10*u))=38+81*u :=
  affine_tail 10 473 38 81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) u

theorem merged_10_473 {k v w : ℕ} (pos : 0 < k) (addr : terminal v = 1+4^k*w) (cls : 3^k*w % 2^10 = 473) :
    Merged (buyer v) :=
  merged_of_tail pos addr tail_10_473 cls

theorem cofinal_10_473 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧ Merged (buyer v) :=
  row_cofinal (K := 4240) (by decide) (by decide) tail_10_473 (w0 := 8573956655769) (by decide +kernel) (by decide +kernel) (by decide) N

theorem tail_10_587 (u : ℕ) :
    shortcutStep^[10] (1+(587+2^10*u))=47+81*u ∧ shortcutStep^[10] (2+3*(587+2^10*u))=47+81*u :=
  affine_tail 10 587 47 81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) u

theorem merged_10_587 {k v w : ℕ} (pos : 0 < k) (addr : terminal v = 1+4^k*w) (cls : 3^k*w % 2^10 = 587) :
    Merged (buyer v) :=
  merged_of_tail pos addr tail_10_587 cls

theorem cofinal_10_587 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧ Merged (buyer v) :=
  row_cofinal (K := 4240) (by decide) (by decide) tail_10_587 (w0 := 6628330960011) (by decide +kernel) (by decide +kernel) (by decide) N

theorem tail_10_593 (u : ℕ) :
    shortcutStep^[10] (1+(593+2^10*u))=425+729*u ∧ shortcutStep^[10] (2+3*(593+2^10*u))=425+729*u :=
  affine_tail 10 593 425 729 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) u

theorem merged_10_593 {k v w : ℕ} (pos : 0 < k) (addr : terminal v = 1+4^k*w) (cls : 3^k*w % 2^10 = 593) :
    Merged (buyer v) :=
  merged_of_tail pos addr tail_10_593 cls

theorem cofinal_10_593 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧ Merged (buyer v) :=
  row_cofinal (K := 4240) (by decide) (by decide) tail_10_593 (w0 := 18364847253777) (by decide +kernel) (by decide +kernel) (by decide) N

theorem tail_11_315 (u : ℕ) :
    shortcutStep^[11] (1+(315+2^11*u))=38+243*u ∧ shortcutStep^[11] (2+3*(315+2^11*u))=38+243*u :=
  affine_tail 11 315 38 243 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) u

theorem merged_11_315 {k v w : ℕ} (pos : 0 < k) (addr : terminal v = 1+4^k*w) (cls : 3^k*w % 2^11 = 315) :
    Merged (buyer v) :=
  merged_of_tail pos addr tail_11_315 cls

theorem cofinal_11_315 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧ Merged (buyer v) :=
  row_cofinal (K := 4240) (by decide) (by decide) tail_11_315 (w0 := 10143009636219) (by decide +kernel) (by decide +kernel) (by decide) N

theorem tail_11_769 (u : ℕ) :
    shortcutStep^[11] (1+(769+2^11*u))=92+243*u ∧ shortcutStep^[11] (2+3*(769+2^11*u))=92+243*u :=
  affine_tail 11 769 92 243 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) u

theorem merged_11_769 {k v w : ℕ} (pos : 0 < k) (addr : terminal v = 1+4^k*w) (cls : 3^k*w % 2^11 = 769) :
    Merged (buyer v) :=
  merged_of_tail pos addr tail_11_769 cls

theorem cofinal_11_769 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧ Merged (buyer v) :=
  row_cofinal (K := 4240) (by decide) (by decide) tail_11_769 (w0 := 52005343154625) (by decide +kernel) (by decide +kernel) (by decide) N

theorem tail_11_843 (u : ℕ) :
    shortcutStep^[11] (1+(843+2^11*u))=101+243*u ∧ shortcutStep^[11] (2+3*(843+2^11*u))=101+243*u :=
  affine_tail 11 843 101 243 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) u

theorem merged_11_843 {k v w : ℕ} (pos : 0 < k) (addr : terminal v = 1+4^k*w) (cls : 3^k*w % 2^11 = 843) :
    Merged (buyer v) :=
  merged_of_tail pos addr tail_11_843 cls

theorem cofinal_11_843 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧ Merged (buyer v) :=
  row_cofinal (K := 4240) (by decide) (by decide) tail_11_843 (w0 := 14661882219915) (by decide +kernel) (by decide +kernel) (by decide) N

theorem tail_11_849 (u : ℕ) :
    shortcutStep^[11] (1+(849+2^11*u))=911+2187*u ∧ shortcutStep^[11] (2+3*(849+2^11*u))=911+2187*u :=
  affine_tail 11 849 911 2187 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) u

theorem merged_11_849 {k v w : ℕ} (pos : 0 < k) (addr : terminal v = 1+4^k*w) (cls : 3^k*w % 2^11 = 849) :
    Merged (buyer v) :=
  merged_of_tail pos addr tail_11_849 cls

theorem cofinal_11_849 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧ Merged (buyer v) :=
  row_cofinal (K := 4240) (by decide) (by decide) tail_11_849 (w0 := 58532603553297) (by decide +kernel) (by decide +kernel) (by decide) N

theorem tail_11_961 (u : ℕ) :
    shortcutStep^[11] (1+(961+2^11*u))=344+729*u ∧ shortcutStep^[11] (2+3*(961+2^11*u))=344+729*u :=
  affine_tail 11 961 344 729 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) u

theorem merged_11_961 {k v w : ℕ} (pos : 0 < k) (addr : terminal v = 1+4^k*w) (cls : 3^k*w % 2^11 = 961) :
    Merged (buyer v) :=
  merged_of_tail pos addr tail_11_961 cls

theorem cofinal_11_961 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧ Merged (buyer v) :=
  row_cofinal (K := 4240) (by decide) (by decide) tail_11_961 (w0 := 41963404079745) (by decide +kernel) (by decide +kernel) (by decide) N

theorem tail_11_997 (u : ℕ) :
    shortcutStep^[11] (1+(997+2^11*u))=119+243*u ∧ shortcutStep^[11] (2+3*(997+2^11*u))=119+243*u :=
  affine_tail 11 997 119 243 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) u

theorem merged_11_997 {k v w : ℕ} (pos : 0 < k) (addr : terminal v = 1+4^k*w) (cls : 3^k*w % 2^11 = 997) :
    Merged (buyer v) :=
  merged_of_tail pos addr tail_11_997 cls

theorem cofinal_11_997 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧ Merged (buyer v) :=
  row_cofinal (K := 4240) (by decide) (by decide) tail_11_997 (w0 := 48114091763109) (by decide +kernel) (by decide +kernel) (by decide) N

theorem tail_11_1189 (u : ℕ) :
    shortcutStep^[11] (1+(1189+2^11*u))=425+729*u ∧ shortcutStep^[11] (2+3*(1189+2^11*u))=425+729*u :=
  affine_tail 11 1189 425 729 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) u

theorem merged_11_1189 {k v w : ℕ} (pos : 0 < k) (addr : terminal v = 1+4^k*w) (cls : 3^k*w % 2^11 = 1189) :
    Merged (buyer v) :=
  merged_of_tail pos addr tail_11_1189 cls

theorem cofinal_11_1189 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧ Merged (buyer v) :=
  row_cofinal (K := 4240) (by decide) (by decide) tail_11_1189 (w0 := 38072152688229) (by decide +kernel) (by decide +kernel) (by decide) N

theorem tail_11_1301 (u : ℕ) :
    shortcutStep^[11] (1+(1301+2^11*u))=155+243*u ∧ shortcutStep^[11] (2+3*(1301+2^11*u))=155+243*u :=
  affine_tail 11 1301 155 243 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) u

theorem merged_11_1301 {k v w : ℕ} (pos : 0 < k) (addr : terminal v = 1+4^k*w) (cls : 3^k*w % 2^11 = 1301) :
    Merged (buyer v) :=
  merged_of_tail pos addr tail_11_1301 cls

theorem cofinal_11_1301 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧ Merged (buyer v) :=
  row_cofinal (K := 4240) (by decide) (by decide) tail_11_1301 (w0 := 21502953214677) (by decide +kernel) (by decide +kernel) (by decide) N

theorem tail_11_1753 (u : ℕ) :
    shortcutStep^[11] (1+(1753+2^11*u))=209+243*u ∧ shortcutStep^[11] (2+3*(1753+2^11*u))=209+243*u :=
  affine_tail 11 1753 209 243 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) u

theorem merged_11_1753 {k v w : ℕ} (pos : 0 < k) (addr : terminal v = 1+4^k*w) (cls : 3^k*w % 2^11 = 1753) :
    Merged (buyer v) :=
  merged_of_tail pos addr tail_11_1753 cls

theorem cofinal_11_1753 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧ Merged (buyer v) :=
  row_cofinal (K := 4240) (by decide) (by decide) tail_11_1753 (w0 := 48741712955289) (by decide +kernel) (by decide +kernel) (by decide) N

theorem tail_11_1949 (u : ℕ) :
    shortcutStep^[11] (1+(1949+2^11*u))=695+729*u ∧ shortcutStep^[11] (2+3*(1949+2^11*u))=695+729*u :=
  affine_tail 11 1949 695 729 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) u

theorem merged_11_1949 {k v w : ℕ} (pos : 0 < k) (addr : terminal v = 1+4^k*w) (cls : 3^k*w % 2^11 = 1949) :
    Merged (buyer v) :=
  merged_of_tail pos addr tail_11_1949 cls

theorem cofinal_11_1949 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧ Merged (buyer v) :=
  row_cofinal (K := 4240) (by decide) (by decide) tail_11_1949 (w0 := 3678511356765) (by decide +kernel) (by decide +kernel) (by decide) N

#print axioms cofinal_7_49
#print axioms cofinal_8_145
#print axioms cofinal_9_65
#print axioms cofinal_9_209
#print axioms cofinal_9_293
#print axioms cofinal_10_157
#print axioms cofinal_10_193
#print axioms cofinal_10_421
#print axioms cofinal_10_473
#print axioms cofinal_10_587
#print axioms cofinal_10_593
#print axioms cofinal_11_315
#print axioms cofinal_11_769
#print axioms cofinal_11_843
#print axioms cofinal_11_849
#print axioms cofinal_11_961
#print axioms cofinal_11_997
#print axioms cofinal_11_1189
#print axioms cofinal_11_1301
#print axioms cofinal_11_1753
#print axioms cofinal_11_1949
#print axioms merge_clock
end CollatzConjecture.Ray40TwentyMergers
