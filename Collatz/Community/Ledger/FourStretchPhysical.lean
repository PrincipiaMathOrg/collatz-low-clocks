import Collatz.Community.Ledger.ThreeStretchDenominator

namespace CollatzConjecture.FourStretchPhysical
open Function TwoBlockWords ThreeStretchWords ThreeStretchPhysical

/-- Time-ordered expansion: a local carry picks up all later P and all earlier Q. -/
def weighted {R : Type*} [Semiring R] (f : List ℕ → R) : List (List ℕ) → R
  | [] => 0
  | u :: us => (P us.flatten : R) * f u + (Q u : R) * weighted f us

theorem carry_weighted (us : List (List ℕ)) :
    C us.flatten = weighted C us := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    simpa only [List.flatten_cons, C, wordNumerator_append, weighted, P, Q,
      Nat.cast_id] using congrArg (fun x => 3^us.flatten.length * wordNumerator u + 2^u.sum*x) ih

theorem determinant_weighted (i : List ℕ) (us : List (List ℕ)) :
    crossTerm i us.flatten = weighted (crossTerm i) us := by
  induction us with
  | nil => simp [weighted,crossTerm,cycleDenominator,wordNumerator]
  | cons u us ih => simp only [List.flatten_cons, crossTerm_append_right, weighted, ← ih, P, Q, Nat.cast_pow, Nat.cast_ofNat]

theorem determinant_abs_le_weighted (i : List ℕ) (us : List (List ℕ)) :
    (crossTerm i us.flatten).natAbs ≤ weighted (fun u => (crossTerm i u).natAbs) us := by
  induction us with
  | nil => simp [weighted,crossTerm,cycleDenominator,wordNumerator]
  | cons u us ih =>
    rw [List.flatten_cons, crossTerm_append_right, weighted]
    apply (Int.natAbs_add_le _ _).trans
    simpa [P,Q,Int.natAbs_mul] using
      (Nat.add_le_add_left (Nat.mul_le_mul_left (Q u) ih) (P us.flatten * (crossTerm i u).natAbs))

def geomFactor (u : List ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => P u ^ n + Q u * geomFactor u n

theorem p_pow (u : List ℕ) (m : ℕ) : P (blockPow u m) = P u^m := by
  simp [P,length_blockPow,pow_mul']

theorem q_pow (u : List ℕ) (m : ℕ) : Q (blockPow u m) = Q u^m := by
  simp [Q,sum_blockPow,pow_mul']

theorem p_append (u v : List ℕ) : P (u++v) = P u*P v := by simp [P,pow_add]

theorem carry_pow (u : List ℕ) (m : ℕ) : C (blockPow u m) = geomFactor u m * C u := by
  induction m with
  | zero => simp [blockPow,geomFactor,C,wordNumerator]
  | succ m ih =>
    change C (u ++ blockPow u m) = _
    calc
      _ = P (blockPow u m) * C u + Q u * C (blockPow u m) := wordNumerator_append _ _
      _ = _ := by rw [ih,p_pow,geomFactor]; ring

theorem determinant_pow (i u : List ℕ) (m : ℕ) :
    crossTerm i (blockPow u m) = (geomFactor u m : ℤ) * crossTerm i u := by
  induction m with
  | zero => simp [blockPow,geomFactor,crossTerm,cycleDenominator,wordNumerator]
  | succ m ih =>
    change crossTerm i (u ++ blockPow u m) = _
    rw [crossTerm_append_right, ih, geomFactor]
    have hp : (3:ℤ)^(blockPow u m).length=(P u^m:ℕ) := by
      exact_mod_cast p_pow u m
    rw [hp]
    push_cast
    simp only [Q,Nat.cast_pow,Nat.cast_ofNat]
    ring

private theorem physical_split (x k m : ℕ) (A B u W : List ℕ)
    (hp : minimalPeriod oddStep x = k) (hm : 2 ≤ m) (hu : u ≠ [])
    (hw : oddWord x k = A ++ B) (hr : B ++ A = blockPow u m ++ W) :
    0 < cycleDenominator (oddWord x k) ∧ cycleDenominator (oddWord x k) ≤ |crossTerm u W| := by
  have h := physical_cut_of_cyclic_split x k m A B u W hp hm hu hw hr
  have he : cycleDenominator (oddWord x k) = cycleDenominator (blockPow u m ++ W) := by
    rw [hw, ← hr]
    simp [cycleDenominator, Nat.add_comm]
  exact he ▸ ⟨h.1, h.2.2.2.2⟩

/-- Four genuine cyclic cuts of one observed least-period Syracuse word. -/
theorem physical_four_rotated_bounds (x k l m n h : ℕ) (u v w t a b c d : List ℕ)
    (hp : minimalPeriod oddStep x = k)
    (hu : u ≠ []) (hv : v ≠ []) (hw : w ≠ []) (ht : t ≠ [])
    (hl : 2 ≤ l) (hm : 2 ≤ m) (hn : 2 ≤ n) (hh : 2 ≤ h)
    (hword : oddWord x k = blockPow u l ++ a ++ blockPow v m ++ b ++ blockPow w n ++ c ++ blockPow t h ++ d) :
    let D := cycleDenominator (oddWord x k)
    let W₀ := a ++ blockPow v m ++ b ++ blockPow w n ++ c ++ blockPow t h ++ d
    let W₁ := b ++ blockPow w n ++ c ++ blockPow t h ++ d ++ blockPow u l ++ a
    let W₂ := c ++ blockPow t h ++ d ++ blockPow u l ++ a ++ blockPow v m ++ b
    let W₃ := d ++ blockPow u l ++ a ++ blockPow v m ++ b ++ blockPow w n ++ c
    0 < D ∧ D ≤ |crossTerm u W₀| ∧ D ≤ |crossTerm v W₁| ∧
      D ≤ |crossTerm w W₂| ∧ D ≤ |crossTerm t W₃| := by
  let A := blockPow u l
  let B := blockPow v m
  let C' := blockPow w n
  let D' := blockPow t h
  have H₀ := physical_split x k l [] (A++a++B++b++C'++c++D'++d) u (a++B++b++C'++c++D'++d)
    hp hl hu (by simpa [A,B,C',D'] using hword) (by simp [A,List.append_assoc])
  have H₁ := physical_split x k m (A++a) (B++b++C'++c++D'++d) v (b++C'++c++D'++d++A++a)
    hp hm hv (by simpa [A,B,C',D',List.append_assoc] using hword) (by simp [B,List.append_assoc])
  have H₂ := physical_split x k n (A++a++B++b) (C'++c++D'++d) w (c++D'++d++A++a++B++b)
    hp hn hw (by simpa [A,B,C',D',List.append_assoc] using hword) (by simp [C',List.append_assoc])
  have H₃ := physical_split x k h (A++a++B++b++C'++c) (D'++d) t (d++A++a++B++b++C'++c)
    hp hh ht (by simpa [A,B,C',D',List.append_assoc] using hword) (by simp [D',List.append_assoc])
  exact ⟨H₀.1, H₀.2, H₁.2, H₂.2, H₃.2⟩
end CollatzConjecture.FourStretchPhysical
namespace CollatzConjecture.FourStretchPhysical
open TwoBlockWords ThreeStretchWords

def factorFirst (i j t v : List ℕ) (m n h : ℕ) : ℕ :=
  M j^(m-1)*P t^n*P v^h*L i*L j
def factorMiddle (i j t v : List ℕ) (m n h : ℕ) : ℕ :=
  Q j^m*M t^(n-1)*P v^h*L i*L t
def factorLast (i j t v : List ℕ) (m n h : ℕ) : ℕ :=
  Q j^m*Q t^n*M v^(h-1)*L i*L v

private abbrev K (i u : List ℕ) : ℕ := (crossTerm i u).natAbs
private theorem max_bound (u : List ℕ) (hu : ∀ e ∈ u, 0 < e) : M u ≤ L u :=
  max_le (P_le_L u) (Q_le_L u hu)
private theorem denominator_bound (u : List ℕ) : (cycleDenominator u).natAbs ≤ M u := by
  apply (Int.ofNat_le).mp
  rw [Int.natCast_natAbs]
  have h : |(Q u : ℤ) - (P u : ℤ)| ≤ (M u : ℤ) :=
    abs_sub_le_of_nonneg_of_le (by positivity) (by exact_mod_cast (le_max_right (P u) (Q u)))
      (by positivity) (by exact_mod_cast (le_max_left (P u) (Q u)))
  simpa [cycleDenominator,P,Q] using h
private theorem k_single (i u : List ℕ) (hi : ∀ e ∈ i, 0 < e) (hu : ∀ e ∈ u, 0 < e) :
    K i u ≤ 2 * L i * L u := by
  calc
    K i u ≤ C i * (cycleDenominator u).natAbs + C u * (cycleDenominator i).natAbs := by
      simpa [K,crossTerm,C,Int.natAbs_mul] using
        Int.natAbs_sub_le ((wordNumerator i:ℤ)*cycleDenominator u) ((wordNumerator u:ℤ)*cycleDenominator i)
    _ ≤ L i * L u + L u * L i := Nat.add_le_add
      (Nat.mul_le_mul (C_le_L i hi) ((denominator_bound u).trans (max_bound u hu)))
      (Nat.mul_le_mul (C_le_L u hu) ((denominator_bound i).trans (max_bound i hi)))
    _ = _ := by ring

private theorem geom_bound (u : List ℕ) (m : ℕ) : geomFactor u (m+1) ≤ (m+1) * M u^m := by
  induction m with
  | zero => simp [geomFactor]
  | succ m ih =>
    rw [geomFactor]
    calc
      _ ≤ M u^(m+1) + M u*((m+1)*M u^m) := Nat.add_le_add
        (Nat.pow_le_pow_left (le_max_left _ _) _) (Nat.mul_le_mul (le_max_right _ _) ih)
      _ = _ := by ring

private theorem k_power (i u : List ℕ) (m : ℕ) (hi : ∀ e ∈ i, 0 < e) (hu : ∀ e ∈ u, 0 < e) :
    K i (blockPow u (m+1)) ≤ ((m+1)*M u^m) * (2*L i*L u) := by
  simpa only [K,determinant_pow,Int.natAbs_mul,Int.natAbs_natCast] using
    Nat.mul_le_mul (geom_bound u m) (k_single i u hi hu)

private theorem flank (i u : List ℕ) (m pre post s : ℕ) (hs : s ≤ M u) (hu : ∀ e ∈ u, 0 < e) :
    pre*s^(m+1)*post*L i ≤ pre*M u^m*post*L i*L u := by
  calc
    _ ≤ pre*M u^(m+1)*post*L i := by gcongr
    _ = (pre*M u^m*post*L i)*M u := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (max_bound u hu)
-- SEVEN
private theorem seven (i a b c d e f g : List ℕ) :
    K i (a ++ b ++ c ++ d ++ e ++ f ++ g) ≤
      K i a * P b * P c * P d * P e * P f * P g +
      Q a * K i b * P c * P d * P e * P f * P g +
      Q a * Q b * K i c * P d * P e * P f * P g +
      Q a * Q b * Q c * K i d * P e * P f * P g +
      Q a * Q b * Q c * Q d * K i e * P f * P g +
      Q a * Q b * Q c * Q d * Q e * K i f * P g +
      Q a * Q b * Q c * Q d * Q e * Q f * K i g := by
  have base := determinant_abs_le_weighted i [a,b,c,d,e,f,g]
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at base
  simp only [List.append_assoc]
  apply base.trans
  apply le_of_eq
  simp [weighted,P,List.flatten_cons,pow_add,K]
  ring
private theorem one_cut_succ (i j t v a b c d : List ℕ) (m n h : ℕ)
    (hi : ∀ x ∈ i, 0 < x) (hj : ∀ x ∈ j, 0 < x) (ht : ∀ x ∈ t, 0 < x) (hv : ∀ x ∈ v, 0 < x)
    (ha : ∀ x ∈ a, 0 < x) (hb : ∀ x ∈ b, 0 < x) (hc : ∀ x ∈ c, 0 < x) (hd : ∀ x ∈ d, 0 < x) :
    K i (a ++ blockPow j (m+1) ++ b ++ blockPow t (n+1) ++ c ++ blockPow v (h+1) ++ d) ≤
      2*(4+(m+1)+(n+1)+(h+1))*(L a*L b*L c*L d) *
        max (factorFirst i j t v (m+1) (n+1) (h+1))
          (max (factorMiddle i j t v (m+1) (n+1) (h+1)) (factorLast i j t v (m+1) (n+1) (h+1))) := by
  let F := factorFirst i j t v (m+1) (n+1) (h+1)
  let M' := factorMiddle i j t v (m+1) (n+1) (h+1)
  let N := factorLast i j t v (m+1) (n+1) (h+1)
  let Z := max F (max M' N)
  let G := L a*L b*L c*L d
  have hf : F ≤ Z := le_max_left _ _
  have hm : M' ≤ Z := (le_max_left _ _).trans (le_max_right _ _)
  have hn : N ≤ Z := (le_max_right _ _).trans (le_max_right _ _)
  have h0 : P j^(m+1)*P t^(n+1)*P v^(h+1)*L i ≤ F := by
    simpa [F,factorFirst,mul_assoc] using flank i j m 1 (P t^(n+1)*P v^(h+1)) (P j) (le_max_left _ _) hj
  have h2 : Q j^(m+1)*P t^(n+1)*P v^(h+1)*L i ≤ M' := by
    simpa [M',factorMiddle] using flank i t n (Q j^(m+1)) (P v^(h+1)) (P t) (le_max_left _ _) ht
  have h4 : Q j^(m+1)*Q t^(n+1)*P v^(h+1)*L i ≤ N := by
    simpa [N,factorLast] using flank i v h (Q j^(m+1)*Q t^(n+1)) 1 (P v) (le_max_left _ _) hv
  have h6 : Q j^(m+1)*Q t^(n+1)*Q v^(h+1)*L i ≤ N := by
    simpa [N,factorLast] using flank i v h (Q j^(m+1)*Q t^(n+1)) 1 (Q v) (le_max_right _ _) hv
  have hka := k_single i a hi ha
  have hpa := P_le_L a
  have hqa := Q_le_L a ha
  have hkj := k_power i j m hi hj
  have hkb := k_single i b hi hb
  have hpb := P_le_L b
  have hqb := Q_le_L b hb
  have hkt := k_power i t n hi ht
  have hkc := k_single i c hi hc
  have hpc := P_le_L c
  have hqc := Q_le_L c hc
  have hkv := k_power i v h hi hv
  have hkd := k_single i d hi hd
  have hpd := P_le_L d
  have hqd := Q_le_L d hd
  have base := seven i a (blockPow j (m+1)) b (blockPow t (n+1)) c (blockPow v (h+1)) d
  simp only [p_pow,q_pow] at base
  calc
    _ ≤ _ := base
    _ ≤ (2*L i*L a) * (P j)^(m+1) * L b * (P t)^(n+1) * L c * (P v)^(h+1) * L d +
      L a * (((m+1)*M j^m)*(2*L i*L j)) * L b * (P t)^(n+1) * L c * (P v)^(h+1) * L d +
      L a * (Q j)^(m+1) * (2*L i*L b) * (P t)^(n+1) * L c * (P v)^(h+1) * L d +
      L a * (Q j)^(m+1) * L b * (((n+1)*M t^n)*(2*L i*L t)) * L c * (P v)^(h+1) * L d +
      L a * (Q j)^(m+1) * L b * (Q t)^(n+1) * (2*L i*L c) * (P v)^(h+1) * L d +
      L a * (Q j)^(m+1) * L b * (Q t)^(n+1) * L c * (((h+1)*M v^h)*(2*L i*L v)) * L d +
      L a * (Q j)^(m+1) * L b * (Q t)^(n+1) * L c * (Q v)^(h+1) * (2*L i*L d) := by gcongr

    _ = 2*G*(P j^(m+1)*P t^(n+1)*P v^(h+1)*L i + (m+1)*F +
        Q j^(m+1)*P t^(n+1)*P v^(h+1)*L i + (n+1)*M' +
        Q j^(m+1)*Q t^(n+1)*P v^(h+1)*L i + (h+1)*N +
        Q j^(m+1)*Q t^(n+1)*Q v^(h+1)*L i) := by
      simp only [G,F,M',N,factorFirst,factorMiddle,factorLast,Nat.add_sub_cancel]
      ring
    _ ≤ 2*G*(Z+(m+1)*Z+Z+(n+1)*Z+Z+(h+1)*Z+Z) := by
      have ha0 := h0.trans hf
      have ha2 := h2.trans hm
      have ha4 := h4.trans hn
      have ha6 := h6.trans hn
      gcongr
    _ = _ := by change _ = 2*(4+(m+1)+(n+1)+(h+1))*G*Z; ring

/-- Four gap terms and three repeated-template terms are dominated by the largest
of the three template charges. Gaps may be empty. -/
theorem one_cut_bound (i j t v a b c d : List ℕ) (m n h : ℕ)
    (hm : 0 < m) (hn : 0 < n) (hh : 0 < h)
    (hi : ∀ x ∈ i, 0 < x) (hj : ∀ x ∈ j, 0 < x) (ht : ∀ x ∈ t, 0 < x) (hv : ∀ x ∈ v, 0 < x)
    (ha : ∀ x ∈ a, 0 < x) (hb : ∀ x ∈ b, 0 < x) (hc : ∀ x ∈ c, 0 < x) (hd : ∀ x ∈ d, 0 < x) :
    (crossTerm i (a ++ blockPow j m ++ b ++ blockPow t n ++ c ++ blockPow v h ++ d)).natAbs ≤
      2*(4+m+n+h)*(L a*L b*L c*L d) *
        max (factorFirst i j t v m n h) (max (factorMiddle i j t v m n h) (factorLast i j t v m n h)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  exact one_cut_succ i j t v a b c d m n h hi hj ht hv ha hb hc hd
end CollatzConjecture.FourStretchPhysical

#print axioms CollatzConjecture.FourStretchPhysical.carry_weighted
#print axioms CollatzConjecture.FourStretchPhysical.determinant_weighted
#print axioms CollatzConjecture.FourStretchPhysical.determinant_pow
#print axioms CollatzConjecture.FourStretchPhysical.physical_four_rotated_bounds
#print axioms CollatzConjecture.FourStretchPhysical.one_cut_bound
namespace CollatzConjecture.FourStretchPhysical
open TwoBlockWords ThreeStretchWords ThreeStretchPhysical Function

/-- The three template charges at one cyclic cut, including all four gap costs. -/
def cutCharge (i j t v a b c d : List ℕ) (m n h : ℕ) : ℕ :=
  2*(4+m+n+h)*(L a*L b*L c*L d) *
    max (factorFirst i j t v m n h) (max (factorMiddle i j t v m n h) (factorLast i j t v m n h))

/-- The four simultaneous charge inequalities on the *same* positive physical denominator.
All eight word positivity hypotheses follow from the observed odd orbit. -/
theorem physical_four_charge_bounds (x k l m n h : ℕ) (u v w t a b c d : List ℕ)
    (hx : Odd x) (hp : minimalPeriod oddStep x = k)
    (hu : u ≠ []) (hv : v ≠ []) (hw : w ≠ []) (ht : t ≠ [])
    (hl : 2 ≤ l) (hm : 2 ≤ m) (hn : 2 ≤ n) (hh : 2 ≤ h)
    (hword : oddWord x k = blockPow u l ++ a ++ blockPow v m ++ b ++ blockPow w n ++ c ++ blockPow t h ++ d) :
    let D := cycleDenominator (oddWord x k)
    0 < D ∧ D ≤ (cutCharge u v w t a b c d m n h : ℤ) ∧
      D ≤ (cutCharge v w t u b c d a n h l : ℤ) ∧
      D ≤ (cutCharge w t u v c d a b h l m : ℤ) ∧
      D ≤ (cutCharge t u v w d a b c l m n : ℤ) := by
  have hl' : 0 < l := by omega
  have hm' : 0 < m := by omega
  have hn' : 0 < n := by omega
  have hh' : 0 < h := by omega
  have allpos := oddWord_positive x k hx
  rw [hword] at allpos
  simp only [List.mem_append,mem_blockPow_iff hl',mem_blockPow_iff hm',
    mem_blockPow_iff hn',mem_blockPow_iff hh'] at allpos
  have Pu : ∀ e ∈ u, 0 < e := fun e he => allpos e (by tauto)
  have Pv : ∀ e ∈ v, 0 < e := fun e he => allpos e (by tauto)
  have Pw : ∀ e ∈ w, 0 < e := fun e he => allpos e (by tauto)
  have Pt : ∀ e ∈ t, 0 < e := fun e he => allpos e (by tauto)
  have Pa : ∀ e ∈ a, 0 < e := fun e he => allpos e (by tauto)
  have Pb : ∀ e ∈ b, 0 < e := fun e he => allpos e (by tauto)
  have Pc : ∀ e ∈ c, 0 < e := fun e he => allpos e (by tauto)
  have Pd : ∀ e ∈ d, 0 < e := fun e he => allpos e (by tauto)
  obtain ⟨hd,h₀,h₁,h₂,h₃⟩ := physical_four_rotated_bounds x k l m n h u v w t a b c d
    hp hu hv hw ht hl hm hn hh hword
  have castBound {D z : ℤ} {b : ℕ} (h₀ : D ≤ |z|) (h₁ : z.natAbs ≤ b) : D ≤ (b:ℤ) := by
    apply h₀.trans
    rw [← Int.natCast_natAbs]
    exact_mod_cast h₁
  exact ⟨hd,
    castBound h₀ (one_cut_bound u v w t a b c d m n h hm' hn' hh' Pu Pv Pw Pt Pa Pb Pc Pd),
    castBound h₁ (one_cut_bound v w t u b c d a n h l hn' hh' hl' Pv Pw Pt Pu Pb Pc Pd Pa),
    castBound h₂ (one_cut_bound w t u v c d a b h l m hh' hl' hm' Pw Pt Pu Pv Pc Pd Pa Pb),
    castBound h₃ (one_cut_bound t u v w d a b c l m n hl' hm' hn' Pt Pu Pv Pw Pd Pa Pb Pc)⟩
end CollatzConjecture.FourStretchPhysical
#print axioms CollatzConjecture.FourStretchPhysical.physical_four_charge_bounds
