import Collatz.Community.Ledger.PairedWalkDensity

/-! One shared exponent in every bounded window.
After five shortcut steps the pair B=82+288x, 9B-1 becomes the compatible pair
71+243x, 623+2187x. Most residues of x modulo 2^d merge this pair by clock d
(PairedWalk.compatible_density). Within any window of 2^(d-2) consecutive exponents
the powers 3^j are distinct modulo 2^d, so a multiplier s with 2-adic valuation at
most R meets each residue at most 2^R times. A union bound gives one shared j. -/
namespace CollatzConjecture.SharedExponentWindow
open WalletPairedWords PairedWalk
open Filter Topology
open scoped Classical

def p : Arm := ⟨71,243,by decide⟩
def q : Arm := ⟨623,2187,by decide⟩

theorem compat : WalletPairedAll.Compatible p q := ⟨2,0,by decide⟩

theorem step_even {n : ℕ} (h : n%2=0) : shortcutStep n = n/2 := by
  have e : Even n := Nat.even_iff.mpr h
  show (if Even n then n/2 else (3*n+1)/2) = _
  rw [if_pos e]

theorem step_odd {n : ℕ} (h : n%2=1) : shortcutStep n = (3*n+1)/2 := by
  have e : ¬Even n := by rw [Nat.not_even_iff_odd]; exact Nat.odd_iff.mpr h
  show (if Even n then n/2 else (3*n+1)/2) = _
  rw [if_neg e]

theorem five_low (x : ℕ) : shortcutStep^[5] (82+288*x) = val p x := by
  have h1 : shortcutStep (82+288*x) = 41+144*x := by rw [step_even (by omega)]; omega
  have h2 : shortcutStep (41+144*x) = 62+216*x := by rw [step_odd (by omega)]; omega
  have h3 : shortcutStep (62+216*x) = 31+108*x := by rw [step_even (by omega)]; omega
  have h4 : shortcutStep (31+108*x) = 47+162*x := by rw [step_odd (by omega)]; omega
  have h5 : shortcutStep (47+162*x) = 71+243*x := by rw [step_odd (by omega)]; omega
  show shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (82+288*x))))) =
    71+243*x
  rw [h1,h2,h3,h4,h5]

theorem five_high (x : ℕ) : shortcutStep^[5] (9*(82+288*x)-1) = val q x := by
  have h0 : 9*(82+288*x)-1 = 737+2592*x := by omega
  have h1 : shortcutStep (737+2592*x) = 1106+3888*x := by rw [step_odd (by omega)]; omega
  have h2 : shortcutStep (1106+3888*x) = 553+1944*x := by rw [step_even (by omega)]; omega
  have h3 : shortcutStep (553+1944*x) = 830+2916*x := by rw [step_odd (by omega)]; omega
  have h4 : shortcutStep (830+2916*x) = 415+1458*x := by rw [step_even (by omega)]; omega
  have h5 : shortcutStep (415+1458*x) = 623+2187*x := by rw [step_odd (by omega)]; omega
  rw [h0]
  show shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (737+2592*x))))) =
    623+2187*x
  rw [h1,h2,h3,h4,h5]

/-- Lifting the exponent at 2: v₂(3^m-1)=v₂(m)+2 for even m>0, and 1 for odd m. -/
theorem lte {e m : ℕ} (h : 2^(e+2) ∣ 3^m-1) : 2^e ∣ m := by
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · exact dvd_zero _
  rcases Nat.even_or_odd m with ev|od
  · have key := Nat.multiplicity_pow_two_sub_one (x:=3) (n:=m) (by norm_num) (by norm_num)
      hm.ne' ev
    have h4 : multiplicity 2 (3+1) = 2 := by
      rw [show (3:ℕ)+1 = 2^2 by norm_num, multiplicity_pow_self_of_prime Nat.prime_two.prime]
    have h2 : multiplicity 2 (3-1) = 1 := by
      rw [show (3:ℕ)-1 = 2^1 by norm_num, multiplicity_pow_self_of_prime Nat.prime_two.prime]
    have ne : 3^m-1 ≠ 0 := by
      have := Nat.one_lt_pow hm.ne' (by norm_num : 1 < 3)
      omega
    have le := (Nat.pow_dvd_iff_le_multiplicity (by norm_num) ne).mp h
    exact (Nat.pow_dvd_iff_le_multiplicity (by norm_num) hm.ne').mpr (by omega)
  · exfalso
    obtain ⟨k,rfl⟩ := od
    have m4 : 3^(2*k+1) % 4 = 3 := by
      rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
      norm_num
    have one : 1 ≤ 3^(2*k+1) := Nat.one_le_pow _ _ (by norm_num)
    have d4 : 2^2 ∣ 3^(2*k+1)-1 := (pow_dvd_pow 2 (by omega : 2 ≤ e+2)).trans h
    omega

/-- A multiplier with valuation at most R loses at most R bits. -/
theorem fibre_gap {d R s m : ℕ} (hs : ¬2^(R+1) ∣ s) (hd : R+2 ≤ d)
    (h : 2^d ∣ s*(3^m-1)) : 2^(d-R-2) ∣ m := by
  have s0 : s ≠ 0 := by rintro rfl; exact hs (dvd_zero _)
  obtain ⟨v,u,uo,rfl⟩ := Nat.exists_eq_two_pow_mul_odd s0
  have vR : v ≤ R := by
    by_contra c
    exact hs ((pow_dvd_pow 2 (by omega : R+1 ≤ v)).trans (dvd_mul_right _ _))
  have split : 2^d = 2^v*2^(d-v) := by rw [← pow_add]; congr 1; omega
  rw [split, mul_assoc] at h
  have h' := Nat.dvd_of_mul_dvd_mul_left (by positivity) h
  have cop : Nat.Coprime (2^(d-v)) u := Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr uo)
  have h'' := cop.dvd_of_dvd_mul_left h'
  apply lte (e:=d-R-2)
  exact (pow_dvd_pow 2 (by omega : d-R-2+2 ≤ d-v)).trans h''

theorem gap_of_eq {d R s a j m : ℕ} (hs : ¬2^(R+1) ∣ s) (hd : R+2 ≤ d)
    (h : (a+s*3^j)%2^d = (a+s*3^(j+m))%2^d) : 2^(d-R-2) ∣ m := by
  apply fibre_gap hs hd
  have le : s*3^j ≤ s*3^(j+m) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  have mod : s*3^j ≡ s*3^(j+m) [MOD 2^d] := Nat.ModEq.add_left_cancel' a h
  have dv := (Nat.modEq_iff_dvd' le).mp mod
  have eq : s*3^(j+m)-s*3^j = 3^j*(s*(3^m-1)) := by
    rw [Nat.mul_sub_one, Nat.mul_sub, pow_add]
    congr 1 <;> ring
  rw [eq] at dv
  exact (Nat.Coprime.pow d j (by norm_num : Nat.Coprime 2 3)).dvd_of_dvd_mul_left dv

theorem fibre_card {d R s a J y : ℕ} (hs : ¬2^(R+1) ∣ s) (hd : R+2 ≤ d) :
    ((Finset.Ico J (J+2^(d-2))).filter (fun j => (a+s*3^j)%2^d = y)).card ≤ 2^R := by
  have cpos : 0 < 2^(d-R-2) := by positivity
  have hK : 2^(d-2) = 2^(d-R-2)*2^R := by rw [← pow_add]; congr 1; omega
  calc _ ≤ (Finset.range (2^R)).card := by
        apply Finset.card_le_card_of_injOn (fun j => (j-J)/2^(d-R-2))
        · intro j hj
          simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_setOf_eq] at hj
          simp only [Finset.coe_range, Set.mem_Iio]
          apply Nat.div_lt_of_lt_mul
          omega
        · intro j hj k hk e
          simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_setOf_eq] at hj hk
          simp only at e
          have q1 := Nat.div_add_mod (j-J) (2^(d-R-2))
          have q2 := Nat.div_add_mod (k-J) (2^(d-R-2))
          have r1 := Nat.mod_lt (j-J) cpos
          have r2 := Nat.mod_lt (k-J) cpos
          rw [e] at q1
          generalize 2^(d-R-2)*((k-J)/2^(d-R-2)) = W at q1 q2
          rcases Nat.le_total j k with jk|kj
          · have g := gap_of_eq (a:=a) (j:=j) (m:=k-j) hs hd
              (by rw [show j+(k-j)=k by omega, hj.2, hk.2])
            have := Nat.eq_zero_of_dvd_of_lt g (by omega)
            omega
          · have g := gap_of_eq (a:=a) (j:=k) (m:=j-k) hs hd
              (by rw [show k+(j-k)=j by omega, hj.2, hk.2])
            have := Nat.eq_zero_of_dvd_of_lt g (by omega)
            omega
    _ = 2^R := Finset.card_range _

/-- Residues modulo 2^d on which the compatible pair has not merged by clock d. -/
noncomputable def bad (d : ℕ) : Finset ℕ := Finset.range (2^d) \ words p q d

theorem bad_card (d : ℕ) : ((bad d).card : ℝ) = 2^d - count p q d := by
  have sub : words p q d ⊆ Finset.range (2^d) := Finset.filter_subset _ _
  have h := Finset.card_sdiff_add_card_eq_card sub
  have c : count p q d = ((words p q d).card : ℝ) := rfl
  rw [Finset.card_range] at h
  have h' : ((bad d).card : ℝ) + (words p q d).card = 2^d := by
    exact_mod_cast h
  rw [c]
  linarith

theorem win_of_good {d x : ℕ} (h : x%2^d ∉ bad d) :
    shortcutStep^[d] (val p x) = shortcutStep^[d] (val q x) := by
  have lt : x%2^d < 2^d := Nat.mod_lt _ (by positivity)
  have w : x%2^d ∈ words p q d := by
    by_contra c
    exact h (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr lt, c⟩)
  have win : Win p q d (x%2^d) := (Finset.mem_filter.mp w).2
  have := win (x/2^d)
  rwa [Nat.mod_add_div] at this

theorem choose_depth (N R : ℕ) : ∃ d, R+2 ≤ d ∧ N*(bad d).card < 2^(d-2) := by
  have ε : (0:ℝ) < 1/(8*((N:ℝ)+1)) := by positivity
  have ev := (compatible_density compat).eventually (lt_mem_nhds (show 1-1/(8*((N:ℝ)+1)) < 1 by linarith))
  obtain ⟨d,hd,hf⟩ := ((eventually_ge_atTop (R+2)).and ev).exists
  refine ⟨d,hd,?_⟩
  have pd : (0:ℝ) < 2^d := by positivity
  have fr : fraction p q d = count p q d/2^d := rfl
  rw [fr, lt_div_iff₀ pd] at hf
  have bc := bad_card d
  have bad_lt : ((bad d).card : ℝ) < 1/(8*((N:ℝ)+1))*2^d := by nlinarith
  have hp : (2:ℝ)^(d-2)*4 = 2^d := by
    rw [show (4:ℝ) = 2^2 by norm_num, ← pow_add]; congr 1; omega
  have key : (N:ℝ)*(bad d).card < 2^(d-2) := by
    have n0 : (0:ℝ) ≤ N := by positivity
    have step : (N:ℝ)*(bad d).card ≤ N*(1/(8*((N:ℝ)+1))*2^d) := by
      exact mul_le_mul_of_nonneg_left bad_lt.le n0
    have tail : (N:ℝ)*(1/(8*((N:ℝ)+1))*2^d) < 2^(d-2) := by
      rw [← hp]
      have np : (0:ℝ) < (N:ℝ)+1 := by positivity
      rw [show (N:ℝ)*(1/(8*((N:ℝ)+1))*(2^(d-2)*4)) = (N/((N:ℝ)+1))*(2^(d-2)/2) by
        field_simp; ring]
      have : (N:ℝ)/((N:ℝ)+1) < 1 := by rw [div_lt_one np]; linarith
      have p2 : (0:ℝ) < 2^(d-2) := by positivity
      nlinarith
    linarith
  exact_mod_cast key

theorem shared_exponent (L R : ℕ) : ∃ K > 0, ∃ D : ℕ, ∀ (a s : Fin L → ℕ) (J : ℕ),
    (∀ i, ¬ 2^(R+1) ∣ s i) → ∃ j, J ≤ j ∧ j < J+K ∧ ∀ i,
      let B := 82+288*(a i+s i*3^j); shortcutStep^[D] B = shortcutStep^[D] (9*B-1) := by
  obtain ⟨d,hd,small⟩ := choose_depth (L*2^R) R
  refine ⟨2^(d-2), by positivity, d+5, ?_⟩
  intro a s J hs
  let Ws := Finset.Ico J (J+2^(d-2))
  let badJ : Fin L → Finset ℕ := fun i => Ws.filter (fun j => (a i+s i*3^j)%2^d ∈ bad d)
  have each : ∀ i, (badJ i).card ≤ 2^R*(bad d).card := by
    intro i
    apply Finset.card_le_mul_card_image_of_maps_to (f:=fun j => (a i+s i*3^j)%2^d)
    · intro j hj
      exact (Finset.mem_filter.mp hj).2
    · intro y _
      calc _ ≤ (Ws.filter (fun j => (a i+s i*3^j)%2^d = y)).card := by
            apply Finset.card_le_card
            intro j hj
            obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hj
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, h2⟩
        _ ≤ 2^R := fibre_card (hs i) hd
  have union : (Finset.univ.biUnion badJ).card < Ws.card := by
    calc _ ≤ ∑ i, (badJ i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin L, 2^R*(bad d).card := Finset.sum_le_sum (fun i _ => each i)
      _ = L*2^R*(bad d).card := by simp [Finset.sum_const, Finset.card_univ]; ring
      _ < 2^(d-2) := small
      _ = Ws.card := by simp [Ws]
  obtain ⟨j,hj,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card union
  have hjW := Finset.mem_Ico.mp hj
  refine ⟨j,hjW.1,hjW.2,?_⟩
  intro i
  have good : (a i+s i*3^j)%2^d ∉ bad d := by
    intro c
    exact hn (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hj,c⟩⟩)
  show shortcutStep^[d+5] (82+288*(a i+s i*3^j)) =
    shortcutStep^[d+5] (9*(82+288*(a i+s i*3^j))-1)
  rw [Function.iterate_add_apply, Function.iterate_add_apply, five_low, five_high]
  exact win_of_good good

#print axioms lte
#print axioms fibre_card
#print axioms choose_depth
#print axioms shared_exponent
end CollatzConjecture.SharedExponentWindow
