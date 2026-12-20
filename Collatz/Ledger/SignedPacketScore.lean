import Collatz.Ledger.HLScopeWeighted
import Collatz.Ledger.SignedPacketRuns
import Collatz.Ledger.SignedPulseRestart
import Collatz.Ledger.ShortcutOddCountMoment

/-!
# A limit score for signed packet restarts

The comparison is with the initial caller. All variables in the inductive
bound are natural numbers. The two clocks can differ by arbitrary amounts.
-/

namespace CollatzConjecture.SignedPacketScore

open Function SignedPacketSwitch HLScopeScore

set_option maxHeartbeats 600000

/-- C accounts for future inhomogeneous terms of the input recurrence. -/
structure Bound (y m k v C : ℕ) (f : Chart) : Prop where
  here : f.atValue v (shortcutStep^[k] y)
  paid : 2^k * f.a * (v+C) ≤ shortcutSlope k y * m * f.q

variable {e : Edge} {f : Chart} {y m k v w C D : ℕ}

/-- The certified residue is forced by the two affine identities. -/
theorem residue (ev : e.valid) (hv : e.input v w) (hy : e.src.atValue v y) :
    y % 2^e.h = e.r := by
  obtain ⟨hp,hq,hg,hr,hs,ho⟩ := ev
  have he : 2^e.h * (e.dst.a*w + e.dst.c) + e.dst.q * shortcutSlope e.h e.r * e.r =
      2^e.h * (e.dst.q * shortcutStep^[e.h] e.r + e.dst.d) +
        e.dst.q * shortcutSlope e.h e.r * y := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp hq)
    unfold Edge.input at hv
    unfold Chart.atValue at hy
    zify at hs ho hv hy ⊢
    linear_combination
      (e.src.q : ℤ) * 2^e.h * e.dst.a * hv -
      (e.p : ℤ) * e.dst.q * (shortcutSlope e.h e.r : ℤ) * hy -
      (v : ℤ) * hs - ho
  have hm : Nat.ModEq (2^e.h) (e.dst.q * shortcutSlope e.h e.r * e.r)
      (e.dst.q * shortcutSlope e.h e.r * y) := by
    have hh := congrArg (fun z => z % (2^e.h)) he
    simpa [Nat.add_mod, Nat.ModEq] using hh
  have hc : Nat.Coprime (2^e.h) (e.dst.q * shortcutSlope e.h e.r) := by
    rw [shortcutSlope_eq_three_pow]
    exact (hg.mul_right ((by decide : Nat.Coprime 2 3).pow_right _)).pow_left _
  have hx : y % 2^e.h = e.r % 2^e.h := (hm.cancel_left_of_coprime hc).symm
  rwa [Nat.mod_eq_of_lt hr] at hx

theorem Bound.step (a : Bound y m k v C e.src) (ev : e.valid) (hv : e.input v w)
    (hb : e.p * (w+D) ≤ e.u * (v+C)) : Bound y m (k+e.h) w D e.dst := by
  constructor
  · rw [Nat.add_comm, iterate_add_apply]
    exact Edge.advance ev hv a.here
  have eq : shortcutSlope e.h (shortcutStep^[k] y) = shortcutSlope e.h e.r := by
    rw [shortcutSlope_eq_three_pow, shortcutSlope_eq_three_pow,
      ← shortcutOddCount_mod_pow e.h (shortcutStep^[k] y), residue ev hv a.here]
  obtain ⟨hp,hq,_,_,hs,_⟩ := ev
  rw [shortcutSlope_add, eq, pow_add]
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hp hq)
  calc
    _ = 2^k * (e.src.q * 2^e.h * e.dst.a) * (e.p*(w+D)) := by ring
    _ ≤ 2^k * (e.src.q * 2^e.h * e.dst.a) * (e.u*(v+C)) := Nat.mul_le_mul_left _ hb
    _ = (e.src.q * 2^e.h * e.dst.a * e.u) * (2^k * (v+C)) := by ring
    _ = (e.p * e.dst.q * shortcutSlope e.h e.r) * (2^k * e.src.a * (v+C)) := by
      rw [← hs]; ring
    _ ≤ (e.p * e.dst.q * shortcutSlope e.h e.r) *
        (shortcutSlope k y * m * e.src.q) := Nat.mul_le_mul_left _ a.paid
    _ = _ := by ring

theorem Bound.score (a : Bound y m k v C f)
    (hq : 0 < f.q) (hd : f.c ≤ f.d+f.a*C) : shortcutEndpointScore k y ≤ m := by
  have he := a.here
  unfold Chart.atValue at he
  have hv : f.q * shortcutStep^[k] y ≤ f.a * (v+C) := by
    rw [Nat.mul_add]
    omega
  have pay : 2^k * shortcutStep^[k] y ≤ m * shortcutSlope k y := by
    apply Nat.le_of_mul_le_mul_left _ hq
    calc
      _ = 2^k * (f.q * shortcutStep^[k] y) := by ring
      _ ≤ 2^k * (f.a * (v+C)) := Nat.mul_le_mul_left _ hv
      _ = 2^k * f.a * (v+C) := by ring
      _ ≤ _ := a.paid
      _ = _ := by ring
  rw [shortcutSlope_eq_three_pow] at pay
  unfold shortcutEndpointScore
  apply (div_le_iff₀ (by positivity)).mpr
  exact_mod_cast pay

theorem cofinal (hy : 0 < y)
    (ha : ∀ n : ℕ, ∃ k ≥ n, ∃ (v C : ℕ) (f : Chart),
      Bound y m k v C f ∧ 0 < f.q ∧ f.c ≤ f.d+f.a*C) :
    HasUnboundedOrbit y ∧ shortcutLimitScore y ≤ m := by
  apply limit_le hy
  intro ε hε n
  obtain ⟨k,hk,_,_,_,a,hq,hd⟩ := ha n
  exact ⟨k,hk,(a.score hq hd).trans (by linarith)⟩

def Cheaper (m : ℕ) : Prop :=
  ∃ y : ℕ, 0 < y ∧ HasUnboundedOrbit y ∧ shortcutLimitScore y ≤ m

theorem Cheaper.excludes (a : Cheaper m) (hp : 0 < m) (he : HasUnboundedOrbit m)
    (ho : ¬ Even m) (W : ℕ → ℝ) (hw : 0 < W m) (ht : ∀ y, W y ≤ W m) :
    ¬ (∀ y, 0 < y → HasUnboundedOrbit y →
      W m * shortcutLimitScore m ≤ W y * shortcutLimitScore y) := by
  rintro least
  obtain ⟨y,hy,hu,hs⟩ := a
  have hl := endpoint_le hp he 1
  have gt : (m : ℝ) < shortcutLimitScore m := by
    have h₁ : shortcutStep m = (3*m+1)/2 := by simp [shortcutStep,ho]
    have h₂ : 2 * shortcutStep m = 3*m+1 := by
      rw [h₁]
      simp only [Nat.even_iff] at ho
      omega
    have hh : 2 * (shortcutStep m : ℝ) = 3*(m:ℝ)+1 := by exact_mod_cast h₂
    simp only [shortcutEndpointScore, shortcutOddCount, ho, ite_false, iterate_one,
      zero_add, pow_one] at hl
    linarith
  have hn : 0 ≤ shortcutLimitScore y :=
    (Nat.cast_nonneg y).trans (shortcutLimitScore_ge_start hy hu)
  exact (not_lt_of_ge (least _ hy hu))
    ((mul_le_mul_of_nonneg_right (ht y) hn).trans_lt
      (mul_lt_mul_of_pos_left (hs.trans_lt gt) hw))

#print axioms residue
#print axioms Bound.step
#print axioms Bound.score
#print axioms cofinal
#print axioms Cheaper.excludes

open SignedPulseRestart (Packets)
open HLScopeWeighted (weight)

/-- The first three packets must be zero even at the weighted minimum. -/
theorem opening {v b : ℕ → ℕ} (hm : HLScopeWeighted.Least m) (p : Packets m v b) :
    ∃ n w : ℕ, 3 ≤ n ∧ 0 < w ∧ w % 8 = 7 ∧ v 0 = 8^n*w ∧
      v n = 9^n*w ∧ b n = 1 ∧ ∀ i < n, b i = 0 := by
  have h0 := p.1
  have hz (n : ℕ) (zero : ∀ i < n, b i = 0) :
      ∃ w, v 0 = 8^n*w ∧ v n = 9^n*w := by
    have hv : 8^n * v n = 9^n * v 0 := by
      induction n with
      | zero => simp
      | succ n ih =>
        have h := (p.2 n).2
        rw [zero n (by omega),add_zero] at h
        rw [pow_succ,pow_succ]
        linear_combination 8^n*h + 9*ih (fun i hi => zero i (by omega))
    have hq : Nat.Coprime (8^n) (9^n) :=
      ((by decide : Nat.Coprime 8 9).pow_left n).pow_right n
    obtain ⟨w,hw⟩ := hq.dvd_of_dvd_mul_left (show 8^n ∣ 9^n*v 0 from ⟨v n,hv.symm⟩)
    refine ⟨w,hw,?_⟩
    rw [hw] at hv
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 8^n)
    linear_combination hv
  have occ : ∃ n, b n = 1 := by
    by_contra! no
    obtain ⟨w,hw,_⟩ := hz (v 0) (fun i _ => by have := (p.2 i).1; have := no i; omega)
    have hw' : 0 < w := by
      by_contra! h
      rw [show w=0 by omega,mul_zero] at hw
      omega
    have := (Nat.lt_two_pow_self (n:=v 0)).trans_le
      ((Nat.pow_le_pow_left (show 2 ≤ 8 by decide) _).trans (Nat.le_mul_of_pos_right _ hw'))
    omega
  classical
  let n := Nat.find occ
  have hn : b n = 1 := Nat.find_spec occ
  have hnz (i) (hi : i < n) : b i = 0 := by
    have hi' : b i ≠ 1 := Nat.find_min occ hi
    have := (p.2 i).1
    omega
  obtain ⟨w,hw,hv⟩ := hz n hnz
  have h := (p.2 n).2
  rw [hn,hv] at h
  have hw8 : w % 8 = 7 := by
    have e : (9:ℕ)^n % 8 = 1 := by rw [Nat.pow_mod]; simp
    have eq : (9*(9^n*w)+1) % 8 = 0 := by omega
    rw [Nat.add_mod,Nat.mul_mod,Nat.mul_mod (9^n),e] at eq
    omega
  refine ⟨n,w,?_,by omega,hw8,hw,hv,hn,hnz⟩
  by_contra! hlt
  rw [hw] at h0
  interval_cases n
  · have hh := hm.critical 2
    rw [← shortcutOddCount_mod_pow, show m % 2^2 = 1 by norm_num at h0 ⊢; omega] at hh
    exact (by decide : ¬ 27*2^2 ≤ 28*3^shortcutOddCount 2 1) hh
  · have hh := hm.critical 5
    rw [← shortcutOddCount_mod_pow, show m % 2^5 = 11 by norm_num at h0 ⊢; omega] at hh
    exact (by decide : ¬ 27*2^5 ≤ 28*3^shortcutOddCount 5 11) hh
  · have hh := hm.critical 8
    rw [← shortcutOddCount_mod_pow, show m % 2^8 = 123 by norm_num at h0 ⊢; omega] at hh
    exact (by decide : ¬ 27*2^8 ≤ 28*3^shortcutOddCount 8 123) hh

theorem excludes_packets {v b : ℕ → ℕ} (hm : HLScopeWeighted.Least m) (p : Packets m v b)
    (a : Cheaper m) : False := by
  obtain ⟨n,w,hn,_,hw,hv,_⟩ := opening hm p
  have ht : HLScopePrice.Tagged m :=
    HLScopePrice.packet_tag (w:=w) (by omega : 2 ≤ n)
      (p.1.trans (by rw [hv]; ring)) (by omega)
  have he : weight m = 28 := by simp [weight,ht]
  exact a.excludes hm.pos hm.escapes (Nat.not_even_iff_odd.mpr hm.odd)
    (fun t => (weight t : ℝ)) (by rw [he]; norm_num)
    (fun t => by rw [he]; exact_mod_cast (HLScopeWeighted.bounds t).2) hm.minimal

#print axioms opening
#print axioms excludes_packets

section RunComparison
open SignedPacketRuns

private def Ready (s : State) (b : ℕ → ℕ) (i : ℕ) : Prop :=
  s.last = b i ∧ ∀ j < s.wait, b (i+1+j) = s.last

/-- The two input digits spend at most one unit of allowance. -/
theorem runs_score {L : List State} {z o x y k : ℕ} {b v : ℕ → ℕ} {s₀ : State}
    (hc : Closed L z o) (hs : s₀ ∈ L) (hx : 0 < y)
    (ha : ∀ s ∈ L, 0 < s.f.q ∧ s.f.c ≤ s.f.d+s.f.a*1)
    (hv : Stream x b v) (hr : Runs z o b) (hb : s₀.last = b 0)
    (hh : ∀ j < s₀.wait, b (1+j) = s₀.last)
    (hy : Bound y m k (v 1) 1 s₀.f) : Cheaper m := by
  have walk (i : ℕ) : ∃ s ∈ L, Ready s b i ∧
      ∃ l ≥ i, Bound y m l (v (i+1)) 1 s.f := by
    induction i with
    | zero => exact ⟨s₀,hs,⟨hb,hh⟩,k,Nat.zero_le _,hy⟩
    | succ i ih =>
      obtain ⟨s,hmem,⟨hl,hw⟩,l,hl',hlv⟩ := ih
      have legal : s.wait = 0 ∨ s.last = b (i+1) := by
        by_cases h : s.wait = 0
        · exact Or.inl h
        · exact Or.inr (hw 0 (by omega)).symm
      have hd : b (i+1) ∈ ([0,1] : List ℕ) := by
        have := hr.1 (i+1)
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
      obtain ⟨t,ht,htl,htw,he⟩ := (hc s hmem).2.2.2 _ hd legal
      refine ⟨t,ht,⟨htl,?_⟩,l+3,by omega,?_⟩
      · intro j hj
        rw [htw] at hj
        by_cases ha : s.last = b (i+1)
        · rw [ite_eq_left ha] at hj
          rw [htl, ← ha, show i.succ+1+j = i+1+(j+1) by omega]
          exact hw (j+1) (by omega)
        · rw [ite_eq_right ha] at hj
          rw [htl, show i.succ+1+j = i+1+(j+1) by omega]
          exact hr.2 i (by rwa [hl] at ha) (j+1) (by omega)
      · refine Bound.step hlv he (hv.2 (i+1)) ?_
        have := hr.1 (i+1)
        have := hv.2 (i+1)
        change 8 * (v (i+1+1)+1) ≤ 9 * (v (i+1)+1)
        omega
  refine ⟨y,hx,cofinal hx (fun i => ?_)⟩
  obtain ⟨s,hs,_,k,hk,hb⟩ := walk i
  exact ⟨k,hk,v (i+1),1,s.f,hb,ha s hs⟩

set_option maxHeartbeats 2500000 in
private theorem tables : Closed wide 2 4 ∧ Closed short 2 2 ∧ Closed freeZero 1 3 := by
  decide +kernel

private def firstWide : Edge :=
  ⟨⟨1693,2,10,0⟩, ⟨1693,729,7290,0⟩, 8,6561,0,2,3⟩
private def firstShort : Edge :=
  ⟨⟨1971,2,7,0⟩, ⟨73,27,188,0⟩, 8,6561,1,2,3⟩
private def firstFree : Edge :=
  ⟨⟨365,2,3,0⟩, ⟨365,243,562,0⟩, 8,2187,1,2,3⟩

private theorem starts : firstWide.valid ∧ firstShort.valid ∧ firstFree.valid := by
  decide +kernel

/-- Opening with at least four zero packets. Subsequent one runs have
length at least four and the other zero runs have length at least two. -/
theorem wide_descent {w : ℕ} {b v : ℕ → ℕ} (hw : 0 < w)
    (hv : Stream (729*w) b v) (h : b 0 = 0) (hr : Runs 2 4 b) :
    Cheaper (1024*w-5) := by
  have he : 8 * v 1 = 9 * v 0 + b 0 := hv.2 0
  rw [hv.1,h] at he
  let y := (1693*w-10)/2
  have eq : firstWide.src.atValue w y := by
    change 2*y+10 = 1693*w+0
    dsimp only [y]
    omega
  apply runs_score (y := y) (s₀ := ⟨firstWide.dst,0,0⟩) (k := 2) tables.1
    (by decide) (by dsimp [y]; omega) (by decide +kernel) hv hr h.symm (by intro j hj; exact False.elim (Nat.not_lt_zero j hj))
  have inp : firstWide.input w (v 1) := by
    change 8 * v 1 = 6561*w+0
    omega
  refine ⟨Edge.advance starts.1 inp eq,?_⟩
  have r : y % 2^2 = 3 := residue starts.1 inp eq
  have sl : shortcutSlope 2 y = 9 := by
    rw [shortcutSlope_eq_three_pow, ← shortcutOddCount_mod_pow, r]
    decide
  change 2^2 * 1693 * (v 1+1) ≤ shortcutSlope 2 y * (1024*w-5) * 729
  rw [sl]
  omega

/-- Exactly three opening zeros. Both run minima in the remainder may
be reduced to two, including the first pair of ones. -/
theorem short_descent {w : ℕ} {b v : ℕ → ℕ} (hw : 0 < w)
    (hv : Stream (729*w) b v) (h : b 0 = 1) (h1 : b 1 = 1) (hr : Runs 2 2 b) :
    Cheaper (1024*w-5) := by
  have he : 8 * v 1 = 9 * v 0 + b 0 := hv.2 0
  rw [hv.1,h] at he
  let y := (1971*w-7)/2
  have eq : firstShort.src.atValue w y := by
    change 2*y+7 = 1971*w+0
    dsimp only [y]
    omega
  apply runs_score (y := y) (s₀ := ⟨firstShort.dst,1,1⟩) (k := 2) tables.2.1
    (by decide) (by dsimp [y]; omega) (by decide +kernel) hv hr h.symm
  · intro j hj
    change j < 1 at hj
    rw [show j = 0 by omega]
    exact h1
  · have inp : firstShort.input w (v 1) := by
      change 8 * v 1 = 6561*w+1
      omega
    refine ⟨Edge.advance starts.2.1 inp eq,?_⟩
    have r : y % 2^2 = 3 := residue starts.2.1 inp eq
    have sl : shortcutSlope 2 y = 9 := by
      rw [shortcutSlope_eq_three_pow, ← shortcutOddCount_mod_pow, r]
      decide
    change 2^2 * 73 * (v 1+1) ≤ shortcutSlope 2 y * (1024*w-5) * 27
    rw [sl]
    omega

/-- A unified family. The start is 2*(8^3*w)-5. No length upper
bound, no periodicity assumption and no extra trit condition. -/
theorem independent_runs {w : ℕ} {b v : ℕ → ℕ} (hw : 0 < w)
    (hv : Stream (729*w) b v) (hr : Runs 2 4 b)
    (h1 : b 0 = 1 → b 1 = 1) :
    Cheaper (1024*w-5) := by
  by_cases h : b 0 = 0
  · exact wide_descent hw hv h hr
  have h' : b 0 = 1 := by have := hr.1 0; omega
  apply short_descent hw hv h' (h1 h')
  refine ⟨hr.1, fun i hi j hj => hr.2 i hi j ?_⟩
  have hj2 : j < 2 := by simpa using hj
  split <;> omega

/-- Use any price which dominates the third comparison. -/
theorem free_zero_transfer {m u : ℕ} {b v : ℕ → ℕ} (hu : 0 < u)
    (hv : Stream (243*u) b v) (h : b 0 = 1) (h1 : b 1 = 1) (h2 : b 2 = 1)
    (hr : Runs 1 3 b) (price : 365*u+2 ≤ 2*m) :
    Cheaper m := by
  have he : 8 * v 1 = 9 * v 0 + b 0 := hv.2 0
  rw [hv.1,h] at he
  let y := (365*u-3)/2
  have eq : firstFree.src.atValue u y := by
    change 2*y+3 = 365*u+0
    dsimp only [y]
    omega
  apply runs_score (y := y) (s₀ := ⟨firstFree.dst,1,2⟩) (k := 2) tables.2.2
    (by decide) (by dsimp [y]; omega) (by decide +kernel) hv hr h.symm
  · intro j hj
    change j < 2 at hj
    rcases (show j = 0 ∨ j = 1 by omega) with h0|h0 <;> rw [h0]
    · exact h1
    · exact h2
  · have inp : firstFree.input u (v 1) := by
      change 8 * v 1 = 2187*u+1
      omega
    refine ⟨Edge.advance starts.2.2 inp eq,?_⟩
    have r : y % 2^2 = 3 := residue starts.2.2 inp eq
    have sl : shortcutSlope 2 y = 9 := by
      rw [shortcutSlope_eq_three_pow, ← shortcutOddCount_mod_pow, r]
      decide
    change 2^2 * 365 * (v 1+1) ≤ shortcutSlope 2 y * m * 243
    rw [sl]
    omega

/-- The first zero run can be any length from 3 to 8. No restriction
at all on subsequent positive zero-run lengths. -/
theorem free_zero_descent {n w : ℕ} {b v : ℕ → ℕ} (hw : 0 < w)
    (hlo : 3 ≤ n) (hhi : n ≤ 8)
    (hv : Stream (9^n*w) b v) (h : b 0 = 1) (h1 : b 1 = 1) (h2 : b 2 = 1)
    (hr : Runs 1 3 b) :
    Cheaper (2*8^n*w-5) := by
  have he : 9^n*w = 243 * (3^(2*n-5)*w) := by
    interval_cases n <;> norm_num <;> ring
  rw [he] at hv
  apply free_zero_transfer (by positivity) hv h h1 h2 hr
  interval_cases n <;> norm_num <;> omega


#print axioms runs_score
#print axioms independent_runs
#print axioms free_zero_descent

end RunComparison

section Impulses
open SignedPulseRestart (chart Rec Steps growth upper aligned Isolated isolated_returns)

theorem pulse_score {u r : ℕ → ℕ} {i : ℕ} {G : ℕ → Prop}
    (h : Rec u r) (hs : Steps u i G) (hd : SignedPulseRestart.Q ∣ u i)
    (hp : SignedPulseRestart.A * (u i + 1) ≤ SignedPulseRestart.Q * m) : Cheaper m := by
  obtain ⟨k,hk⟩ := hd
  have hi := growth h i
  let y := SignedPulseRestart.A*k - 7
  have hk0 : 0 < k := by
    by_contra! hf
    rw [show k=0 by omega, mul_zero] at hk
    omega
  have hy : 0 < y ∧ Bound y m 0 (u i - 1) 2 chart := by
    refine ⟨?_,?_,?_⟩
    · unfold y SignedPulseRestart.A; omega
    · change SignedPulseRestart.Q*y + 7*SignedPulseRestart.Q = SignedPulseRestart.A*(u i-1) + SignedPulseRestart.A
      unfold y
      unfold SignedPulseRestart.A SignedPulseRestart.Q at *
      omega
    · change 2^0*SignedPulseRestart.A*(u i-1+2) ≤ shortcutSlope 0 y*m*SignedPulseRestart.Q
      rw [shortcutSlope]
      unfold SignedPulseRestart.A SignedPulseRestart.Q at *
      omega
  have walk (l : ℕ) : ∃ j t, i ≤ j ∧ l ≤ t ∧ G j ∧
      Bound y m t (u j-1) 2 chart := by
    induction l with
    | zero => exact ⟨i,0,le_rfl,le_rfl,hs.1,hy.2⟩
    | succ l ih =>
      obtain ⟨j,t,hj,hl,hg,ha⟩ := ih
      obtain ⟨n,b,z,hn,hv,hw,ht⟩ := hs.2 j hj hg
      refine ⟨j+n,t+3*n,by omega,by omega,ht,?_⟩
      refine Bound.step ha hv hw ?_
      have hrec : Rec (fun a => u (j+a)) (fun a => r (j+a)) := by
        refine ⟨by simpa using (show 2 ≤ u j by have := growth h j; omega),?_⟩
        intro a
        simpa [Nat.add_assoc] using h.2 (j+a)
      have hupper := upper hrec n
      change 8^n * (u (j+n)-1+2) ≤ 9^n * (u j-1+2)
      rw [show u j-1+2=u j+1 by have := growth h j; omega,
          show u (j+n)-1+2=u (j+n)+1 by have := growth h (j+n); omega]
      simpa using hupper
  refine ⟨y,hy.1,cofinal hy.1 (fun l => ?_)⟩
  obtain ⟨j,t,_,hl,_,ha⟩ := walk l
  exact ⟨t,hl,u j-1,2,chart,ha,by decide,by decide⟩

theorem isolated_score {u r : ℕ → ℕ} {m : ℕ} (h : Rec u r) (hs : Isolated r)
    (hp : SignedPulseRestart.A * 9^18 * (u 0+1) ≤ SignedPulseRestart.Q * 8^18 * m) :
    Cheaper m := by
  obtain ⟨i,hi,hd⟩ := aligned h hs
  apply pulse_score (G:=fun _ => True) h _ hd
  · have hi' : 9^i*8^18 ≤ 8^i*9^18 := by
      obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hi
      have ha : 8^t ≤ 9^t := Nat.pow_le_pow_left (by decide) _
      rw [ht, pow_add,pow_add]
      linear_combination (8^i*9^i)*ha
    have hup : 8^18 * (u i+1) ≤ 9^18 * (u 0+1) := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 8^i by positivity)
      linear_combination 8^18 * upper h i + (u 0+1) * hi'
    unfold SignedPulseRestart.A SignedPulseRestart.Q at hp ⊢
    norm_num at hp hup
    omega
  · refine ⟨trivial,?_⟩
    intro j hj _
    obtain ⟨n,b,z,hp',hv,he⟩ := isolated_returns h hs i j hj
    exact ⟨n,b,z,hp',hv,he,trivial⟩

theorem impulse_budget {m p u : ℕ} {v b : ℕ → ℕ}
    (h : Packets m v b) (hsize : 300 ≤ m) (hb : p ≤ 50) (hu : u ≤ v 0 + v p + 1) :
    SignedPulseRestart.A * 9^18 * (u+1) ≤ SignedPulseRestart.Q * 8^18 * m := by
  have hx := h.1
  have hu' : Rec v (fun j => b j + 1) := by
    refine ⟨by omega, fun i => ?_⟩
    obtain ⟨ha,hh⟩ := h.2 i
    dsimp
    omega
  have hp : 9^p*8^50 ≤ 8^p*9^50 := by
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hb
    have ha : 8^t ≤ 9^t := Nat.pow_le_pow_left (by decide) _
    rw [ht,pow_add,pow_add]
    linear_combination (8^p*9^p)*ha
  have h50 : 8^50*(v p+1) ≤ 9^50*(v 0+1) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 8^p by positivity)
    linear_combination 8^50 * upper hu' p + (v 0+1)*hp
  unfold SignedPulseRestart.A SignedPulseRestart.Q
  norm_num at h50 ⊢
  omega

theorem copy_score {m p : ℕ} {v b : ℕ → ℕ}
    (h : Packets m v b) (hsize : 300 ≤ m) (ha : 0 < p) (hb : p ≤ 50)
    (hs : ∀ i, b (i+p) ≠ b i → ∀ j, i < j → j < i+10 → b (j+p) = b j) :
    Cheaper m := by
  have hx := h.1
  have hi (i : ℕ) : i+2 ≤ v i := by
    induction i with
    | zero => omega
    | succ j ih =>
      have := (h.2 j).2
      omega
  have hm : StrictMono v := strictMono_nat_of_lt_succ (fun j => by
    have := (h.2 j).2
    have := hi j
    omega)
  let u := fun j => v (j+p) - v j
  let r := fun j => b (j+p) + 1 - b j
  have he (j : ℕ) : r j ≤ 2 ∧ 8*u (j+1)+1 = 9*u j+r j := by
    obtain ⟨hj,hh⟩ := h.2 j
    obtain ⟨hk,hk'⟩ := h.2 (j+p)
    have := hm (show j < j+p by omega)
    have := hm (show j+1 < j+1+p by omega)
    dsimp [u,r]
    rw [show j+1+p=j+p+1 by omega]
    omega
  have hr : Isolated r := by
    intro i hne j hlt hle
    have hni : b (i+p) ≠ b i := by
      dsimp [r] at hne
      omega
    have := hs i hni j hlt hle
    dsimp [r]
    omega
  have hu : 2 ≤ u 0 := by
    have hu0 : 0 < u 0 := Nat.sub_pos_of_lt (hm (by omega))
    obtain ⟨h0,e0⟩ := he 0
    obtain ⟨h1,e1⟩ := he 1
    change 8*u 1+1=9*u 0+r 0 at e0
    change 8*u 2+1=9*u 1+r 1 at e1
    by_cases hz : r 0 = 1
    · omega
    have := hr 0 hz 1 (by decide) (by decide)
    omega
  exact isolated_score ⟨hu,he⟩ hr (impulse_budget h hsize hb (by dsimp [u]; simp; omega))

theorem flip_score {m p : ℕ} {v b : ℕ → ℕ}
    (h : Packets m v b) (hsize : 300 ≤ m) (hb : p ≤ 50)
    (hs : ∀ i, b (i+p) = b i → ∀ j, i < j → j < i+10 → b (j+p) ≠ b j) :
    Cheaper m := by
  let u := fun j => v j + v (j+p) + 1
  let r := fun j => b j + b (j+p)
  have hh : Rec u r := by
    have := h.1
    refine ⟨by dsimp [u]; omega,fun j => ?_⟩
    obtain ⟨hj,hh⟩ := h.2 j
    obtain ⟨hk,hk'⟩ := h.2 (j+p)
    dsimp [u,r]
    rw [show j+1+p=j+p+1 by omega]
    omega
  have hr : Isolated r := by
    intro i hne j hlt hle
    have hni : b (i+p) = b i := by
      have := (h.2 i).1
      have := (h.2 (i+p)).1
      dsimp [r] at hne
      omega
    have := hs i hni j hlt hle
    have := (h.2 j).1
    have := (h.2 (j+p)).1
    dsimp [r]
    omega
  exact isolated_score hh hr (impulse_budget h hsize hb (by simp [u]))

theorem prediction_fails {m p : ℕ} {v b : ℕ → ℕ}
    (h : Packets m v b) (ha : 0 < p) (hb : p ≤ 50)
    (hmin : HLScopeWeighted.Least m) :
    (∃ i j, i < j ∧ j < i+10 ∧ b (i+p) ≠ b i ∧ b (j+p) ≠ b j) ∧
    (∃ i j, i < j ∧ j < i+10 ∧ b (i+p) = b i ∧ b (j+p) = b j) := by
  have hm : 300 ≤ m := by
    obtain ⟨n,w,hn,hw,_,hv,_⟩ := opening hmin h
    have hl := (Nat.pow_le_pow_right (show 0 < 8 by decide) hn).trans
      (Nat.le_mul_of_pos_right _ hw)
    have hh := h.1
    norm_num at hl
    omega
  constructor
  · by_contra hn
    apply excludes_packets hmin h
    exact copy_score h hm ha hb (fun i hi j hj hk => by
      by_contra hn'
      exact hn ⟨i,j,hj,hk,hi,hn'⟩)
  · by_contra hn
    apply excludes_packets hmin h
    exact flip_score h hm hb (fun i hi j hj hk hn' =>
      hn ⟨i,j,hj,hk,hi,hn'⟩)


#print axioms pulse_score
#print axioms isolated_score
#print axioms prediction_fails

end Impulses

theorem odd_slope (k t : ℕ) (ht : 0 < t) :
    shortcutSlope k (2^k*t-1) = 3^k := by
  induction k generalizing t with
  | zero => simp [shortcutSlope]
  | succ k ih =>
    have pos : 0 < 2^k*t := by positivity
    have odd : ¬Even (2^(k+1)*t-1) := by
      rw [pow_succ',mul_assoc,Nat.even_iff]
      omega
    have step : shortcutStep (2^(k+1)*t-1) = 2^k*(3*t)-1 := by
      rw [shortcutStep,ite_eq_right odd,pow_succ',mul_assoc,mul_left_comm (2^k)]
      omega
    rw [shortcutSlope,ite_eq_right odd,step,ih (3*t) (by positivity)]
    ring

/- A direct comparison on the binary switch menu. -/
set_option maxHeartbeats 2200000 in
private theorem switches : ∀ l ∈ menu, l.edge.valid ∧ 0 < l.edge.h ∧
    0 < l.src.q ∧ l.src.c ≤ l.src.d+l.src.a*1 ∧ l.edge.p + l.edge.b ≤ l.edge.u := by
  decide +kernel

theorem switch_score {z : ℕ} (hy : 0 < y) (hp : Accepted z)
    (h0 : Bound y m k z 1 O) : Cheaper m := by
  obtain ⟨l,v,hv,hs,h⟩ := hp
  have walk (j : ℕ) : ∃ i ≥ j, Bound y m i (v j) 1 (l j).src := by
    induction j with
    | zero => exact ⟨k, Nat.zero_le _, by rwa [hv,hs]⟩
    | succ j ih =>
      obtain ⟨i,hi,ha⟩ := ih
      obtain ⟨hv,hk,_,_,hc⟩ := switches _ (h j).1
      have inp : (l j).edge.input (v j) (v (j+1)) := (h j).2.2
      refine ⟨i+(l j).edge.h,by omega,?_⟩
      rw [← (h j).2.1]
      refine Bound.step ha hv inp ?_
      unfold Edge.input at inp
      rw [Nat.mul_add,Nat.mul_add (_ : ℕ) (v j),mul_one,mul_one]
      omega
  refine ⟨y,hy,cofinal hy (fun n => ?_)⟩
  obtain ⟨i,hi,ha⟩ := walk n
  obtain ⟨_,_,hq,hd,_⟩ := switches _ (h n).1
  exact ⟨i,hi,v n,1,(l n).src,ha,hq,hd⟩

theorem accepted {n w : ℕ} (hn : 2 ≤ n) (hw : 0 < w)
    (hp : Accepted (9^n*w)) :
    Cheaper (2*8^n*w-5) := by
  let d := 2*n-2
  have fe : 2*8^n*w = 2^(n+3)*(2^d*w) := by
    rw [← mul_assoc, ← pow_add, show n+3+d = 3*n+1 by dsimp only [d]; omega,
      pow_succ', pow_mul, show (2:ℕ)^3 = 8 by decide]
  have low : 0 < 2^d*w := by positivity
  have cost : 32*(2^d*w) ≤ 2*8^n*w := by
    rw [fe]
    exact Nat.mul_le_mul_right _ (show 2^5 ≤ (2:ℕ)^(n+3) from
      Nat.pow_le_pow_right (by decide) (by omega))
  have hpw : 0 < 17*w := by positivity
  have gyd : 0 < 2^d*(17*w)-1 := by rw [mul_left_comm]; omega
  apply switch_score (k:=d) gyd hp
  have he : 9*3^d = 9^n := by
    rw [show (9:ℕ) = 3^2 by decide, ← pow_add,
      show 2+d = 2*n by dsimp only [d]; omega, pow_mul]
  constructor
  · change 9*shortcutStep^[d] (2^d*(17*w)-1)+9 = 17*(9^n*w)+0
    rw [adaptive_odd_shift d _ hpw,← he]
    have h := Nat.mul_pos (show 0 < 3^d by positivity) hpw
    have hz : 17*(9*3^d*w) = 9*(3^d*(17*w)) := by ring
    omega
  · change 2^d*17*(9^n*w+1) ≤ shortcutSlope d (2^d*(17*w)-1)*(2*8^n*w-5)*9
    rw [odd_slope d _ hpw,mul_right_comm (3^d),mul_comm (3^d),he]
    have enough : 17 ≤ 9^n*w := le_trans (by decide : 17 ≤ 9^2)
      ((Nat.pow_le_pow_right (by decide) hn).trans (Nat.le_mul_of_pos_right _ hw))
    calc
      _ ≤ 2^d * (18*(9^n*w)) := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
      _ = 9^n * (18*(2^d*w)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

#print axioms odd_slope
#print axioms switch_score
#print axioms accepted

end CollatzConjecture.SignedPacketScore
