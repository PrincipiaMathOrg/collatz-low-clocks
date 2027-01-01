import Collatz.Ledger.HLMinusTwo
import Collatz.Ledger.HLScopeField
import Collatz.Ledger.HLScopeRoot
import Collatz.Ledger.HLScopeInterlace

/-!
# Priority among escaping odd itineraries

First prefer a finite-range solution at −2. Then prefer any given finite
list of properties preserved by odd shifts and signed schedules. Finally
minimize the limit score K. Properties gained at a suffix do not need a
price bound. The B visitor need only land in the first class, while W
preserves all earlier tests through its signed schedule.
-/

namespace CollatzConjecture.HLPriority

open HLScopeFilter HLScopeLagScore HLScopeLift HLScopeRange
open HLScopeCommon (shift pos_shift unb_shift score_shift visitorDate vp vq visitor)
open Finset

abbrev Seq := ℕ → ℕ

variable {x e y f : Seq} {p q : Terms} {d D : ℕ} {w : Seq}

structure Test where
  holds : Seq → Prop
  tail : ∀ {e : Seq}, holds e → ∀ i, holds (fun n => e (i+n))
  signed : ∀ {x e : Seq} {p q : Terms} {d D : ℕ} {w : Seq},
    Schedule x e p q d D w → holds e → holds (fun i => w (i+1)-w i)

def spectral (R : ℝ) : Test where
  holds := Light R
  tail := by
    rintro e ⟨⟨B,b⟩,U,fin,h⟩ i
    refine ⟨⟨B,fun n => b (i+n)⟩,fun n => U (i+n),?_,fun n => h (i+n)⟩
    apply fin.subset
    rintro _ ⟨n,rfl⟩
    exact ⟨i+n,rfl⟩
  signed := fun s h => transfer s h

def fieldTest {F : Type} [Field F] [CharZero F] (R : F) : Test where
  holds := HLScopeField.Light R
  tail := by
    rintro e ⟨⟨B,b⟩,U,fin,h⟩ i
    refine ⟨⟨B,fun n => b (i+n)⟩,fun n => U (i+n),?_,fun n => h (i+n)⟩
    apply fin.subset
    rintro _ ⟨n,rfl⟩
    exact ⟨i+n,rfl⟩
  signed := fun s h => HLScopeField.transfer s h

def keep (L : List Test) (e f : Seq) : Prop := ∀ a ∈ L, a.holds e → a.holds f

theorem keep_tail (L : List Test) (e : Seq) (i : ℕ) : keep L e (fun n => e (i+n)) :=
  fun a _ h => a.tail h i

theorem keep_signed (L : List Test) (s : Schedule x e p q d D w) :
    keep L e (fun i => w (i+1)-w i) := fun a _ h => a.signed s h

theorem keep.trans {L : List Test} {g : Seq} (h : keep L e f) (j : keep L f g) : keep L e g :=
  fun a ha t => j a ha (h a ha t)

def Available (A : Seq → Prop) : Prop :=
  ∃ x e, Marks x e ∧ HasUnboundedOrbit (x 0) ∧ A e

private theorem score_min {A : Seq → Prop} (h : Available A) :
    ∃ x e, Marks x e ∧ HasUnboundedOrbit (x 0) ∧ A e ∧
      ∀ {y f}, Marks y f → HasUnboundedOrbit (y 0) → A f →
        shortcutLimitScore (x 0) ≤ shortcutLimitScore (y 0) := by
  classical
  obtain ⟨x,e,hx,u,a⟩ := h
  let E (m : ℕ) := ∃ z g, z 0 = m ∧ Marks z g ∧ HasUnboundedOrbit m ∧ A g
  obtain ⟨B,b⟩ := exists_nat_gt (shortcutLimitScore (x 0))
  let S := (range (B+1)).filter E
  have cap : (x 0 : ℝ) ≤ B := (shortcutLimitScore_ge_start (pos_shift hx 0) u).trans b.le
  have cap' : x 0 ≤ B := by exact_mod_cast cap
  have mem : x 0 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),x,e,rfl,hx,u,a⟩
  obtain ⟨m,ms,least⟩ := exists_min_image S shortcutLimitScore ⟨_,mem⟩
  obtain ⟨_,z,g,rfl,hz,v,c⟩ := mem_filter.mp ms
  refine ⟨z,g,hz,v,c,?_⟩
  intro y f hy uy ay
  by_cases le : y 0 ≤ B
  · exact least _ (mem_filter.mpr ⟨mem_range.mpr (by omega),y,f,rfl,hy,uy,ay⟩)
  have gt : (B:ℝ) ≤ y 0 := by exact_mod_cast (lt_of_not_ge le).le
  exact (least _ mem).trans (b.le.trans (gt.trans (shortcutLimitScore_ge_start (pos_shift hy 0) uy)))

theorem choose_from (L : List Test) {A : Seq → Prop} (h : Available A) :
    ∃ x e, Marks x e ∧ HasUnboundedOrbit (x 0) ∧ A e ∧
      ∀ {y f}, Marks y f → HasUnboundedOrbit (y 0) → A f → keep L e f →
        keep L f e ∧ shortcutLimitScore (x 0) ≤ shortcutLimitScore (y 0) := by
  induction L generalizing A with
  | nil =>
    obtain ⟨x,e,hx,u,a,k⟩ := score_min h
    exact ⟨x,e,hx,u,a,fun hy uy ay _ => ⟨fun _ m => by simp at m,k hy uy ay⟩⟩
  | cons t L ih =>
    let B (g : Seq) := A g ∧ (Available (fun f => A f ∧ t.holds f) → t.holds g)
    have hb : Available B := by
      by_cases r : Available (fun f => A f ∧ t.holds f)
      · obtain ⟨x,e,hx,u,a,b⟩ := r
        exact ⟨x,e,hx,u,a,fun _ => b⟩
      obtain ⟨x,e,hx,u,a⟩ := h
      exact ⟨x,e,hx,u,a,fun v => (r v).elim⟩
    obtain ⟨x,e,hx,u,⟨a,b⟩,k⟩ := ih hb
    refine ⟨x,e,hx,u,a,?_⟩
    intro y f hy uy ay r
    have fy : B f := ⟨ay,fun v => r t List.mem_cons_self (b v)⟩
    obtain ⟨s,j⟩ := k hy uy fy (fun z m => r z (List.mem_cons_of_mem _ m))
    refine ⟨?_,j⟩
    intro z hz q
    rcases List.mem_cons.mp hz with rfl|g
    · exact b ⟨y,f,hy,uy,ay,q⟩
    exact s z g q

noncomputable def tests (L : List Test) : List Test :=
  spectral (-2) :: spectral HLScopeRoot.R :: spectral 2 :: L

/-- All comparison conclusions except the H,K obstruction only use
this part of the witness. It also supports other orders of preference. -/
structure Compared (L : List Test) (x e : Seq) : Prop where
  marks : Marks x e
  escapes : HasUnboundedOrbit (x 0)
  compare : ∀ {y f}, Marks y f → HasUnboundedOrbit (y 0) → keep (tests L) e f →
    keep (tests L) f e ∧ shortcutLimitScore (x 0) ≤ shortcutLimitScore (y 0)

structure First (L : List Test) (x e : Seq) : Prop where
  marks : Marks x e
  escapes : HasUnboundedOrbit (x 0)
  preferred : Available (Light (-2)) → Light (-2) e
  compare : ∀ {y f}, Marks y f → HasUnboundedOrbit (y 0) → keep (tests L) e f →
    keep (tests L) f e ∧ shortcutLimitScore (x 0) ≤ shortcutLimitScore (y 0)

theorem First.compared {L : List Test} (h : First L x e) : Compared L x e :=
  ⟨h.marks,h.escapes,h.compare⟩

instance {L : List Test} : Coe (First L x e) (Compared L x e) := ⟨First.compared⟩

theorem choose_first (L : List Test) {m : ℕ} (hp : 0 < m) (hu : HasUnboundedOrbit m) :
    ∃ x e, First L x e := by
  let A (e : Seq) := Available (Light (-2)) → Light (-2) e
  have ha : Available A := by
    by_cases q : Available (Light (-2))
    · obtain ⟨x,e,hx,u,r⟩ := q
      exact ⟨x,e,hx,u,fun _ => r⟩
    obtain ⟨n,hn⟩ := HLScopeScore.exists_least hp hu
    obtain ⟨x,e,e0,hx⟩ := HLAlternatingPrice.marks_of_odd hn.odd
    exact ⟨x,e,hx,e0.symm ▸ hn.escapes,fun v => (q v).elim⟩
  obtain ⟨x,e,hx,u,a,k⟩ := choose_from (tests L) ha
  refine ⟨x,e,hx,u,a,?_⟩
  intro y f hy uy r
  exact k hy uy (fun v => r (spectral (-2)) List.mem_cons_self (a v)) r

variable {L : List Test}

theorem First.no_packet (h : First L x e) (i : ℕ) : ¬ Packet (fun n => e (i+n)) := by
  intro g
  have hx := shift h.marks i
  have u := unb_shift h.marks h.escapes i
  have l := h.preferred (HLMinusTwo.visitor_light hx u g)
  exact HLMinusTwo.packet_heavy hx u g ((spectral (-2)).tail l i)

theorem Compared.no_highLow (h : Compared L x e) (i : ℕ) : ¬ HighLow (fun n => e (i+n)) := by
  intro g
  have hx := shift h.marks i
  have u := unb_shift h.marks h.escapes i
  have s := visitor hx g
  have a := s.admissible (pos_shift h.marks i) u
  have j := (h.compare a.output (a.unbounded u)
    ((keep_tail _ e i).trans (keep_signed _ s))).1
  have l := j (spectral HLScopeRoot.R) (List.mem_cons_of_mem _ List.mem_cons_self)
    (HLScopeRoot.visitor_light hx g)
  exact HLScopeRoot.highLow_heavy hx u g ((spectral HLScopeRoot.R).tail l i)

#print axioms choose_first
#print axioms First.no_packet
#print axioms Compared.no_highLow

theorem Compared.positive (h : Compared L x e) : 0 < shortcutLimitScore (x 0) :=
  HLScopeWeighted.positive (pos_shift h.marks 0) h.escapes

theorem Compared.critical (h : Compared L x e) (i : ℕ) : 2^date e i ≤ 3^i := by
  have v := (h.compare (shift h.marks i) (unb_shift h.marks h.escapes i)
    (keep_tail _ e i)).2
  change shortcutLimitScore (x 0) ≤ shortcutLimitScore (x i) at v
  rw [score_shift h.marks h.escapes i] at v
  have k := le_of_mul_le_mul_right ((one_mul _).trans_le v) h.positive
  rw [le_div_iff₀ (by positivity),one_mul] at k
  exact_mod_cast k

/-- A feasible schedule at any suffix must satisfy every selected test
in both directions. The original score sets the lower bound. -/
theorem Compared.suffix (h : Compared L x e) (i : ℕ)
    (s : Schedule (fun n => x (i+n)) (fun n => e (i+n)) p q d D w) :
    keep (tests L) (fun n => w (n+1)-w n) e ∧
    leading q * 3^i + 2^date e i*(D*2^(w 0)) ≤ leading p * 3^i := by
  let y := value (fun n => x (i+n)) (fun n => e (i+n)) p q D w
  have u := unb_shift h.marks h.escapes i
  have a := s.admissible (pos_shift h.marks i) u
  obtain ⟨r,k⟩ := h.compare a.output (a.unbounded u) ((keep_tail _ e i).trans (keep_signed _ s))
  refine ⟨r,?_⟩
  change shortcutLimitScore (x 0) ≤ shortcutLimitScore (y 0) at k
  have j := s.score (pos_shift h.marks i) u
  change (leading p:ℝ)*shortcutLimitScore (x i) = (leading q:ℝ)*shortcutLimitScore (x i) +
    ((D:ℝ)*2^(w 0))*shortcutLimitScore (y 0) at j
  rw [score_shift h.marks h.escapes i] at j
  field_simp at j
  have a' := mul_le_mul_of_nonneg_left k
    (show 0 ≤ (2:ℝ)^date e i*((D:ℝ)*2^(w 0)) by positivity)
  have b : ((leading q:ℝ)*3^i + 2^date e i*((D:ℝ)*2^(w 0)))*shortcutLimitScore (x 0) ≤
      ((leading p:ℝ)*3^i)*shortcutLimitScore (x 0) := by
    linarith only [j,a']
  exact_mod_cast le_of_mul_le_mul_right b h.positive

theorem Compared.protected_all (h : Compared L x e) : HLScopeInterlace.Protected x e := by
  intro p q d D w s
  have h0 : Schedule (fun n => x (0+n)) (fun n => e (0+n)) p q d D w := by simpa using s
  simpa [date] using (h.suffix 0 h0).2

theorem Compared.no_switch (h : Compared L x e) {a : ℕ} (lo : 3*2^a < 3^d) (hi : 3^d < 5*2^a) :
    ¬ HLScopeInterlace.Switch e d a :=
  HLScopeInterlace.no_switch h.marks h.protected_all lo hi

variable {h r a b : ℕ}

theorem Compared.no_reversed_spans (hm : Compared L x e)
    (ha : 3^h < 2^a) (hb : 3^r < 2^b) : ¬ Spans e h r a b := by
  have hx := hm.marks
  intro st
  have le := hm.critical r
  have ht : date e (r+h) = date e r+a := by
    have hu := (st 0).1
    simp only [zero_add,date] at hu
    rcases hu with j|k
    · exact j
    · rw [k] at le
      omega
  have h0 : outDate e h r b 0 = a+b := by
    unfold outDate
    simp only [zero_add,date]
    omega
  have z := hm.protected_all (st.schedule hx hb)
  rw [h0] at z
  simp only [positiveTerms,negativeTerms,leading,pow_zero,mul_one,one_mul,Nat.add_zero] at z
  rw [pow_add (3:ℕ) r h, Nat.mul_comm (3^r)] at z
  have lt := Nat.mul_lt_mul_of_pos_right ha (show 0 < (3:ℕ)^r by positivity)
  omega

#print axioms Compared.critical
#print axioms Compared.suffix
#print axioms Compared.protected_all
#print axioms Compared.no_switch
#print axioms Compared.no_reversed_spans

/-- Any root included in the finite list must already give a finite
solution on the selected input whenever a suffix realizes the schedule. -/
theorem Compared.root {F : Type} [Field F] [CharZero F] {R : F} (h : Compared L x e)
    (m : fieldTest R ∈ tests L) (i : ℕ)
    (s : Schedule (fun n => x (i+n)) (fun n => e (i+n)) p q d D w)
    (b : Bounded (fun n => e (i+n)))
    (z : HLScopeField.eval R p = HLScopeField.eval R q) :
    HLScopeField.Light R e :=
  (h.suffix i s).1 _ m (HLScopeField.entry s b z)

theorem Compared.two (h : Compared L x e) (i : ℕ)
    (s : Schedule (fun n => x (i+n)) (fun n => e (i+n)) p q d D w)
    (b : Bounded (fun n => e (i+n)))
    (z : HLScopeField.eval (2:ℝ) p = HLScopeField.eval (2:ℝ) q) :
    Light 2 (fun n => e (i+n)) := by
  have m : spectral 2 ∈ tests L := List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self)
  have l := (h.suffix i s).1 _ m (HLScopeField.entry s b z)
  exact (spectral 2).tail l i

-- Keep the original API, including its stronger global first preference.
theorem First.no_highLow (h : First L x e) (i : ℕ) : ¬ HighLow (fun n => e (i+n)) :=
  h.compared.no_highLow i

theorem First.positive (h : First L x e) : 0 < shortcutLimitScore (x 0) :=
  h.compared.positive

theorem First.critical (h : First L x e) (i : ℕ) : 2^date e i ≤ 3^i :=
  h.compared.critical i

theorem First.suffix (h : First L x e) (i : ℕ)
    (s : Schedule (fun n => x (i+n)) (fun n => e (i+n)) p q d D w) :
    keep (tests L) (fun n => w (n+1)-w n) e ∧
    leading q * 3^i + 2^date e i*(D*2^(w 0)) ≤ leading p * 3^i :=
  h.compared.suffix i s

theorem First.protected_all (h : First L x e) : HLScopeInterlace.Protected x e :=
  h.compared.protected_all

theorem First.no_switch (h : First L x e) {a : ℕ} (lo : 3*2^a < 3^d) (hi : 3^d < 5*2^a) :
    ¬ HLScopeInterlace.Switch e d a :=
  h.compared.no_switch lo hi

theorem First.no_reversed_spans (hm : First L x e)
    (ha : 3^h < 2^a) (hb : 3^r < 2^b) : ¬ Spans e h r a b :=
  hm.compared.no_reversed_spans ha hb

theorem First.root {F : Type} [Field F] [CharZero F] {R : F} (h : First L x e)
    (m : fieldTest R ∈ tests L) (i : ℕ)
    (s : Schedule (fun n => x (i+n)) (fun n => e (i+n)) p q d D w)
    (b : Bounded (fun n => e (i+n)))
    (z : HLScopeField.eval R p = HLScopeField.eval R q) :
    HLScopeField.Light R e :=
  h.compared.root m i s b z

theorem First.two (h : First L x e) (i : ℕ)
    (s : Schedule (fun n => x (i+n)) (fun n => e (i+n)) p q d D w)
    (b : Bounded (fun n => e (i+n)))
    (z : HLScopeField.eval (2:ℝ) p = HLScopeField.eval (2:ℝ) q) :
    Light 2 (fun n => e (i+n)) :=
  h.compared.two i s b z

#print axioms First.critical
#print axioms First.suffix
#print axioms First.protected_all
#print axioms First.no_switch
#print axioms First.no_reversed_spans
#print axioms First.no_highLow
#print axioms Compared.root
#print axioms Compared.two

structure Remaining (L : List Test) (x e : Seq) : Prop where
  first : First L x e
  critical : ∀ i, 2^date e i ≤ 3^i
  protected_all : HLScopeInterlace.Protected x e
  gap : ∀ i, ¬ HighLow (fun n => e (i+n))
  packet : ∀ i, ¬ Packet (fun n => e (i+n))
  spans : ∀ h r a b, 3^h < 2^a → 3^r < 2^b → ¬ Spans e h r a b
  switching : ∀ d a, 3*2^a < 3^d → 3^d < 5*2^a → ¬ HLScopeInterlace.Switch e d a

theorem reduce (L : List Test) {m : ℕ} (hp : 0 < m) (hu : HasUnboundedOrbit m) :
    ∃ x e, Remaining L x e := by
  obtain ⟨x,e,h⟩ := choose_first L hp hu
  exact ⟨x,e,h,h.critical,h.protected_all,h.no_highLow,h.no_packet,
    fun _ _ _ _ ha hb => h.no_reversed_spans ha hb,
    fun _ _ lo hi => h.no_switch lo hi⟩

theorem noDivergentOrbit_iff (L : List Test) :
    NoDivergentOrbit ↔ ¬ ∃ x e, Remaining L x e := by
  constructor
  · rintro h ⟨x,e,r⟩
    exact (hasUnboundedOrbit_iff_not_hasBoundedOrbit _).mp r.first.escapes
      (h _ (pos_shift r.first.marks 0))
  intro h n hp
  by_contra bad
  exact h (reduce L hp ((hasUnboundedOrbit_iff_not_hasBoundedOrbit _).mpr bad))

#print axioms First.root
#print axioms First.two
#print axioms reduce
#print axioms noDivergentOrbit_iff

end CollatzConjecture.HLPriority
