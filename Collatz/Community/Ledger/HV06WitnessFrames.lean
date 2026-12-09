import Collatz.Community.Ledger.HV06PhysicalWitness
import Collatz.Community.Ledger.ForwardEditObstruction

/-!
# Full finite edit-frame cover for HV06

Every concrete ordinary edit script on positive gap words is compressed,
preserving both entire words and every paid column. Common words are encoded
only by (clock, odd count); their symbols remain variable. Three such frames,
with two distinguished common runs, cover arbitrary witness boundaries.
No cutoff, typicality, or asymptotic HV06 conclusion is assumed or asserted.
-/

set_option maxHeartbeats 1000000

namespace CollatzConjecture.HV06WitnessFrames

open ForwardWordScripts HV06PhysicalWitness

/-- Literal words are kept only at paid columns. -/
inductive Frame where
  | terminal (common : List ℕ)
  | next (common : List ℕ) (left right : Option ℕ) (tail : Frame)
  deriving DecidableEq

def Frame.leftWord : Frame → List ℕ
  | .terminal w => w
  | .next w l _ f => w ++ l.toList ++ f.leftWord

def Frame.rightWord : Frame → List ℕ
  | .terminal w => w
  | .next w _ r f => w ++ r.toList ++ f.rightWord

def Frame.edits : Frame → ℕ
  | .terminal _ => 0
  | .next _ _ _ f => f.edits + 1

def Frame.prepend (a : ℕ) : Frame → Frame
  | .terminal w => .terminal (a :: w)
  | .next w l r f => .next (a :: w) l r f

@[simp] theorem Frame.prepend_left (a : ℕ) (f : Frame) :
    (f.prepend a).leftWord = a :: f.leftWord := by cases f <;> rfl

@[simp] theorem Frame.prepend_right (a : ℕ) (f : Frame) :
    (f.prepend a).rightWord = a :: f.rightWord := by cases f <;> rfl

@[simp] theorem Frame.prepend_edits (a : ℕ) (f : Frame) :
    (f.prepend a).edits = f.edits := by cases f <;> rfl

/-- No reduction or deletion of a trailing suffix is performed. -/
def Frame.ofScript {w v : List ℕ} : EditScript w v → Frame
  | .done => .terminal []
  | .keep a s => (Frame.ofScript s).prepend a
  | .substitute a b s => .next [] (some a) (some b) (Frame.ofScript s)
  | .delete a s => .next [] (some a) none (Frame.ofScript s)
  | .insert b s => .next [] none (some b) (Frame.ofScript s)

@[simp] theorem Frame.ofScript_left {w v : List ℕ} (s : EditScript w v) :
    (Frame.ofScript s).leftWord = w := by
  induction s <;> simp_all [Frame.ofScript,Frame.leftWord]

@[simp] theorem Frame.ofScript_right {w v : List ℕ} (s : EditScript w v) :
    (Frame.ofScript s).rightWord = v := by
  induction s <;> simp_all [Frame.ofScript,Frame.rightWord]

@[simp] theorem Frame.ofScript_edits {w v : List ℕ} (s : EditScript w v) :
    (Frame.ofScript s).edits = s.cost := by
  induction s <;> simp_all [Frame.ofScript,Frame.edits,EditScript.cost]

def GapOK (G : ℕ) : Option ℕ → Prop
  | none => True
  | some a => 0 < a ∧ a ≤ G

def Frame.Within (T G : ℕ) : Frame → Prop
  | .terminal w => w.sum ≤ T ∧ w.length ≤ T
  | .next w l r f =>
      (w.sum ≤ T ∧ w.length ≤ T) ∧ GapOK G l ∧ GapOK G r ∧ f.Within T G

theorem positive_length_le_sum (w : List ℕ) (hp : ∀ a ∈ w, 0 < a) :
    w.length ≤ w.sum := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have ha := hp a (by simp)
    have hh := ih (fun b hb => hp b (by simp [hb]))
    simp only [List.length_cons,List.sum_cons]
    omega

/-- Shape and literal bounds follow from the ORIGINAL complete words. -/
theorem Frame.within_of_words (f : Frame) (T G : ℕ)
    (hleft : f.leftWord.sum ≤ T) (hright : f.rightWord.sum ≤ T)
    (hgap : ∀ a ∈ f.leftWord ++ f.rightWord, 0 < a ∧ a ≤ G) :
    f.Within T G := by
  induction f with
  | terminal w =>
    exact ⟨hleft,(positive_length_le_sum w (fun a ha =>
      (hgap a (by simp [Frame.leftWord,Frame.rightWord,ha])).1)).trans hleft⟩
  | next w l r f ih =>
    have hw : w.sum ≤ T := by
      simp only [Frame.leftWord,List.sum_append] at hleft
      omega
    have hwp : ∀ a ∈ w, 0 < a := fun a ha =>
      (hgap a (by simp [Frame.leftWord,Frame.rightWord,ha])).1
    refine ⟨⟨hw,(positive_length_le_sum w hwp).trans hw⟩,?_,?_,?_⟩
    · cases l with
      | none => trivial
      | some a => exact hgap a (by simp [Frame.leftWord])
    · cases r with
      | none => trivial
      | some a => exact hgap a (by simp [Frame.rightWord])
    · apply ih
      · simp only [Frame.leftWord,List.sum_append] at hleft
        omega
      · simp only [Frame.rightWord,List.sum_append] at hright
        omega
      · intro a ha
        apply hgap a
        simp only [Frame.leftWord,Frame.rightWord,List.mem_append] at *
        tauto

abbrev RunCode (T : ℕ) := Fin (T+1) × Fin (T+1)
abbrev GapCode (G : ℕ) := Option (Fin G)

def decodeGap {G : ℕ} (g : GapCode G) : Option ℕ := g.map (fun a => a.val+1)

def encodeGap {G : ℕ} (g : Option ℕ) (h : GapOK G g) : GapCode G :=
  match g with
  | none => none
  | some a => some ⟨a-1,by have hh : 0<a ∧ a≤G := h; omega⟩

@[simp] theorem decode_encode_gap {G : ℕ} (g : Option ℕ) (h : GapOK G g) :
    decodeGap (encodeGap g h) = g := by
  cases g with
  | none => rfl
  | some a =>
    have hh : 0<a ∧ a≤G := h
    simp only [encodeGap,decodeGap,Option.map_some]
    congr 1
    omega

/-- There are m paid columns and m+1 variable common-run shapes. -/
def Code (T G : ℕ) : ℕ → Type
  | 0 => RunCode T
  | m+1 => RunCode T × GapCode G × GapCode G × Code T G m

instance (T G m : ℕ) : Fintype (Code T G m) := by
  induction m with
  | zero => exact inferInstanceAs (Fintype (RunCode T))
  | succ m ih => exact inferInstanceAs
      (Fintype (RunCode T × GapCode G × GapCode G × Code T G m))

instance (T G m : ℕ) : DecidableEq (Code T G m) := by
  induction m with
  | zero => exact inferInstanceAs (DecidableEq (RunCode T))
  | succ m ih => exact inferInstanceAs
      (DecidableEq (RunCode T × GapCode G × GapCode G × Code T G m))

def encodeRun {T : ℕ} (w : List ℕ) (h : w.sum ≤ T ∧ w.length ≤ T) : RunCode T :=
  (⟨w.sum,by omega⟩,⟨w.length,by omega⟩)

def Frame.encode (f : Frame) {T G : ℕ} (h : f.Within T G) : Code T G f.edits :=
  match f with
  | .terminal w => encodeRun w h
  | .next w l r f => (encodeRun w h.1,encodeGap l h.2.1,
      encodeGap r h.2.2.1,f.encode h.2.2.2)

/-- The actual common words are existential; only their shapes are fixed. -/
def Code.Realizes {T G : ℕ} : {m : ℕ} → Code T G m → List ℕ → List ℕ → Prop
  | 0,c,w,v => w=v ∧ w.sum=c.1.val ∧ w.length=c.2.val
  | _m+1,c,w,v => ∃ a p q : List ℕ,
      a.sum=c.1.1.val ∧ a.length=c.1.2.val ∧ c.2.2.2.Realizes p q ∧
      w=a++(decodeGap c.2.1).toList++p ∧
      v=a++(decodeGap c.2.2.1).toList++q

theorem Frame.encode_realizes (f : Frame) {T G : ℕ} (h : f.Within T G) :
    (f.encode h).Realizes f.leftWord f.rightWord := by
  induction f with
  | terminal w => exact ⟨rfl,rfl,rfl⟩
  | next w l r f ih =>
    refine ⟨w,f.leftWord,f.rightWord,rfl,rfl,ih h.2.2.2,?_,?_⟩
    · simp [Frame.encode,decode_encode_gap,Frame.leftWord]
    · simp [Frame.encode,decode_encode_gap,Frame.rightWord]

/-- An actual ordinary script, including unmatched tails, lies in the
finite family with its exact paid-column count. -/
theorem actual_script_cover {w v : List ℕ} (s : EditScript w v) (T G : ℕ)
    (hw : w.sum ≤ T) (hv : v.sum ≤ T)
    (hgap : ∀ a ∈ w++v, 0<a ∧ a≤G) :
    ∃ c : Code T G s.cost, c.Realizes w v := by
  let f := Frame.ofScript s
  have hf : f.Within T G := Frame.within_of_words f T G
    (by simpa [f] using hw) (by simpa [f] using hv) (by simpa [f] using hgap)
  have hc := f.encode_realizes hf
  rw [← Frame.ofScript_edits s]
  exact ⟨f.encode hf,by simpa only [f,Frame.ofScript_left,Frame.ofScript_right] using hc⟩

theorem code_card (T G m : ℕ) :
    Fintype.card (Code T G m) =
      (T+1)^(2*(m+1)) * (G+1)^(2*m) := by
  induction m with
  | zero =>
    change Fintype.card (Fin (T+1) × Fin (T+1)) = _
    simp [Fintype.card_prod,Fintype.card_fin,pow_two]
  | succ m ih =>
    change Fintype.card (RunCode T × GapCode G × GapCode G × Code T G m)=_
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_option,ih]
    simp only [show 2*(m+1+1)=2*(m+1)+2 by omega,
      show 2*(m+1)=2*m+2 by omega,pow_add,pow_two]
    ring

abbrev WitnessCode (T G i j k : ℕ) :=
  Code T G i × RunCode T × Code T G j × RunCode T × Code T G k

theorem witness_code_card (T G i j k : ℕ) :
    Fintype.card (WitnessCode T G i j k) =
      (T+1)^(2*(i+j+k+5)) * (G+1)^(2*(i+j+k)) := by
  simp only [WitnessCode,Fintype.card_prod,code_card,Fintype.card_fin]
  simp only [show 2*(i+j+k+5)=2*(i+1)+2+2*(j+1)+2+2*(k+1) by omega,
    show 2*(i+j+k)=2*i+2*j+2*k by omega,pow_add,pow_two]
  ring

abbrev Budget (K : ℕ) :=
  {p : Fin (K+1) × Fin (K+1) × Fin (K+1) // p.1.val+p.2.1.val+p.2.2.val ≤ K}

abbrev WitnessUniverse (K T G : ℕ) :=
  (p : Budget K) × WitnessCode T G p.val.1.val p.val.2.1.val p.val.2.2.val

/-- The full universe is bounded before looking at any physical source,
so source-dependent script and witness choices introduce no extra factor. -/
theorem witness_universe_card (K T G : ℕ) :
    Fintype.card (WitnessUniverse K T G) ≤
      (K+1)^3 * (T+1)^(2*K+10) * (G+1)^(2*K) := by
  classical
  have hb : Fintype.card (Budget K) ≤ (K+1)^3 := by
    calc
      _ ≤ Fintype.card (Fin (K+1) × Fin (K+1) × Fin (K+1)) :=
        Fintype.card_subtype_le _
      _ = _ := by simp [pow_succ,mul_assoc]
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _p : Budget K, (T+1)^(2*K+10)*(G+1)^(2*K) := by
      apply Finset.sum_le_sum
      intro p _
      rw [witness_code_card]
      apply Nat.mul_le_mul
      · exact Nat.pow_le_pow_right (by omega) (by have := p.property; omega)
      · exact Nat.pow_le_pow_right (by omega) (by have := p.property; omega)
    _ = Fintype.card (Budget K) * ((T+1)^(2*K+10)*(G+1)^(2*K)) := by simp
    _ ≤ _ := by simpa only [mul_assoc] using
        (Nat.mul_le_mul_right ((T+1)^(2*K+10)*(G+1)^(2*K)) hb)

def Code.leftClock {T G : ℕ} : {m : ℕ} → Code T G m → ℕ
  | 0,c => c.1.val
  | _m+1,c => c.1.1.val + (decodeGap c.2.1).toList.sum + c.2.2.2.leftClock

def Code.rightClock {T G : ℕ} : {m : ℕ} → Code T G m → ℕ
  | 0,c => c.1.val
  | _m+1,c => c.1.1.val + (decodeGap c.2.2.1).toList.sum + c.2.2.2.rightClock

def Code.leftOdds {T G : ℕ} : {m : ℕ} → Code T G m → ℕ
  | 0,c => c.2.val
  | _m+1,c => c.1.2.val + (decodeGap c.2.1).toList.length + c.2.2.2.leftOdds

def Code.rightOdds {T G : ℕ} : {m : ℕ} → Code T G m → ℕ
  | 0,c => c.2.val
  | _m+1,c => c.1.2.val + (decodeGap c.2.2.1).toList.length + c.2.2.2.rightOdds

theorem Code.realizes_shape {T G m : ℕ} {c : Code T G m} {w v : List ℕ}
    (h : c.Realizes w v) :
    w.sum=c.leftClock ∧ v.sum=c.rightClock ∧
    w.length=c.leftOdds ∧ v.length=c.rightOdds := by
  induction m generalizing w v with
  | zero =>
    obtain ⟨rfl,hs,hj⟩ := h
    exact ⟨hs,hs,hj,hj⟩
  | succ m ih =>
    obtain ⟨a,p,q,hs,hj,ht,rfl,rfl⟩ := h
    obtain ⟨hps,hqs,hpj,hqj⟩ := ih ht
    simp [Code.leftClock,Code.rightClock,Code.leftOdds,Code.rightOdds,
      List.sum_append,List.length_append,hs,hj,hps,hqs,hpj,hqj,Nat.add_assoc]

def copyMany : ℕ → BridgeTemplate → BridgeTemplate
  | 0,t => t
  | j+1,t => .copy (copyMany j t)

def literalTemplate {G : ℕ} (l r : GapCode G) (t : BridgeTemplate) : BridgeTemplate :=
  match l,r with
  | none,none => t
  | some a,none => .deleteLeft (a.val+1) t
  | none,some b => .insertRight (b.val+1) t
  | some a,some b => .substitute (a.val+1) (b.val+1) t

def Code.template {T G : ℕ} : {m : ℕ} → Code T G m → BridgeTemplate
  | 0,c => copyMany c.2.val .done
  | _m+1,c => copyMany c.1.2.val (literalTemplate c.2.1 c.2.2.1 c.2.2.2.template)

theorem copyMany_applies {t : BridgeTemplate} {U V : List ℕ}
    (a : List ℕ) (h : t.Applies U V) :
    (copyMany a.length t).Applies (a++U) (a++V) := by
  induction a with
  | nil => exact h
  | cons a w ih => exact .copy ih

theorem literalTemplate_applies {G : ℕ} (l r : GapCode G)
    {t : BridgeTemplate} {U V : List ℕ} (h : t.Applies U V) :
    (literalTemplate l r t).Applies ((decodeGap l).toList++U) ((decodeGap r).toList++V) := by
  cases l <;> cases r
  · exact h
  · exact .insertRight h
  · exact .deleteLeft h
  · exact .substitute h

/-- All copied symbols remain variable; once the left bridge is known,
this template still uniquely determines the right bridge. -/
theorem Code.template_applies {T G m : ℕ} {c : Code T G m} {w v : List ℕ}
    (h : c.Realizes w v) : c.template.Applies w v := by
  induction m generalizing w v with
  | zero =>
    obtain ⟨rfl,_,hj⟩ := h
    simpa only [Code.template,← hj,List.append_nil] using
      copyMany_applies w (BridgeTemplate.Applies.done)
  | succ m ih =>
    obtain ⟨a,p,q,_,hj,ht,rfl,rfl⟩ := h
    have hh := copyMany_applies a (literalTemplate_applies c.2.1 c.2.2.1 (ih ht))
    simpa only [Code.template,hj,List.append_assoc] using hh

def positiveWords (r : ℕ) : Finset (List ℕ) :=
  (Finset.univ : Finset (Composition r)).image Composition.blocks

theorem mem_positiveWords {r : ℕ} {w : List ℕ} :
    w ∈ positiveWords r ↔ (∀ a ∈ w, 0<a) ∧ w.sum=r := by
  classical
  constructor
  · intro h
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨fun _ ha => c.blocks_pos ha,c.blocks_sum⟩
  · rintro ⟨hp,hs⟩
    exact Finset.mem_image.mpr ⟨⟨w,fun ha => hp _ ha,hs⟩,Finset.mem_univ _,rfl⟩

/-- This is the whole compatible bridge family, not a single chosen pair. -/
noncomputable def Code.bridges {T G m : ℕ} (c : Code T G m) :
    Finset (List ℕ × List ℕ) := by
  classical
  exact ((positiveWords c.leftClock).product (positiveWords c.rightClock)).filter
    (fun UV => c.template.Applies UV.1 UV.2 ∧
      UV.1.length=c.leftOdds ∧ UV.2.length=c.rightOdds)

theorem Code.mem_bridges {T G m : ℕ} (c : Code T G m) (U V : List ℕ) :
    (U,V) ∈ c.bridges ↔
    (∀ a∈U,0<a) ∧ U.sum=c.leftClock ∧
    (∀ a∈V,0<a) ∧ V.sum=c.rightClock ∧
    c.template.Applies U V ∧ U.length=c.leftOdds ∧ V.length=c.rightOdds := by
  classical
  constructor
  · intro h
    obtain ⟨hp,ht,hUj,hVj⟩ := Finset.mem_filter.mp h
    obtain ⟨hU,hV⟩ := Finset.mem_product.mp hp
    obtain ⟨hUp,hUs⟩ := mem_positiveWords.mp hU
    obtain ⟨hVp,hVs⟩ := mem_positiveWords.mp hV
    exact ⟨hUp,hUs,hVp,hVs,ht,hUj,hVj⟩
  · rintro ⟨hUp,hUs,hVp,hVs,ht,hUj,hVj⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨mem_positiveWords.mpr ⟨hUp,hUs⟩,mem_positiveWords.mpr ⟨hVp,hVs⟩⟩,
      ht,hUj,hVj⟩

theorem Code.realizes_mem_bridges {T G m : ℕ} {c : Code T G m} {U V : List ℕ}
    (h : c.Realizes U V) (hU : ∀ a∈U,0<a) (hV : ∀ a∈V,0<a) :
    (U,V) ∈ c.bridges := by
  obtain ⟨hUs,hVs,hUj,hVj⟩ := c.realizes_shape h
  exact (c.mem_bridges U V).mpr
    ⟨hU,hUs,hV,hVs,c.template_applies h,hUj,hVj⟩

/-- In particular, the bridge cost is 2^r rather than 2^(r+t). -/
theorem Code.bridges_card {T G m : ℕ} (c : Code T G m) :
    c.bridges.card ≤ 2^c.leftClock := by
  apply bridge_template_family_card c.bridges c.template c.leftClock
  · intro UV hUV
    exact ((c.mem_bridges UV.1 UV.2).mp hUV).2.2.2.2.1
  · intro UV hUV
    exact ((c.mem_bridges UV.1 UV.2).mp hUV).1
  · intro UV hUV
    exact ((c.mem_bridges UV.1 UV.2).mp hUV).2.1

def WitnessRealizes {T G i j k : ℕ} (c : WitnessCode T G i j k)
    (p p' A U V B q q' : List ℕ) : Prop :=
  c.1.Realizes p p' ∧ A.sum=c.2.1.1.val ∧ A.length=c.2.1.2.val ∧
  c.2.2.1.Realizes U V ∧ B.sum=c.2.2.2.1.1.val ∧ B.length=c.2.2.2.1.2.val ∧
  c.2.2.2.2.Realizes q q'

/-- The cut positions may be chosen separately for every source pair.
There is no assumption that A or B is a maximal common run. -/
theorem actual_witness_cover (K T G : ℕ) (p p' A U V B q q' : List ℕ)
    (sp : EditScript p p') (sb : EditScript U V) (sq : EditScript q q')
    (hcost : sp.cost+sb.cost+sq.cost ≤ K)
    (hleft : (p++A++U++B++q).sum ≤ T)
    (hright : (p'++A++V++B++q').sum ≤ T)
    (hgap : ∀ a ∈ (p++A++U++B++q)++(p'++A++V++B++q'), 0<a ∧ a≤G) :
    ∃ c : WitnessUniverse K T G, WitnessRealizes c.2 p p' A U V B q q' := by
  have hs := hleft
  have ht := hright
  simp only [List.sum_append] at hs ht
  obtain ⟨cp,hcp⟩ := actual_script_cover sp T G (by omega) (by omega) (by
    intro a ha
    apply hgap a
    simp only [List.mem_append] at *
    tauto)
  obtain ⟨cb,hcb⟩ := actual_script_cover sb T G (by omega) (by omega) (by
    intro a ha
    apply hgap a
    simp only [List.mem_append] at *
    tauto)
  obtain ⟨cq,hcq⟩ := actual_script_cover sq T G (by omega) (by omega) (by
    intro a ha
    apply hgap a
    simp only [List.mem_append] at *
    tauto)
  have hA : A.sum≤T ∧ A.length≤T := by
    refine ⟨by omega,(positive_length_le_sum A ?_).trans (by omega)⟩
    intro a ha
    exact (hgap a (by simp [ha])).1
  have hB : B.sum≤T ∧ B.length≤T := by
    refine ⟨by omega,(positive_length_le_sum B ?_).trans (by omega)⟩
    intro a ha
    exact (hgap a (by simp [ha])).1
  let b : Budget K := ⟨(⟨sp.cost,by omega⟩,⟨sb.cost,by omega⟩,⟨sq.cost,by omega⟩),hcost⟩
  exact ⟨⟨b,cp,encodeRun A hA,cb,encodeRun B hB,cq⟩,
    hcp,rfl,rfl,hcb,rfl,rfl,hcq⟩

theorem scale_add (s t j k : ℕ) :
    AdaptiveRestart.scale (s+t) (j+k) =
      AdaptiveRestart.scale s j * AdaptiveRestart.scale t k := by
  unfold AdaptiveRestart.scale
  rw [pow_add,pow_add]
  ring

theorem common_cost_inverse {a R : ℝ} (ha : 0<a) (haR : a≤R) :
    1+R/a ≤ (2*R)/a := by
  apply (le_div_iff₀ ha).mpr
  have he : (R/a)*a=R := div_mul_cancel₀ R ha.ne'
  nlinarith

theorem gap_scale_le_two {G : ℕ} (g : GapCode G) :
    AdaptiveRestart.scale (decodeGap g).toList.sum (decodeGap g).toList.length ≤ 2 := by
  cases g with
  | none => norm_num [decodeGap,AdaptiveRestart.scale]
  | some a =>
    have hp : (2:ℝ) ≤ 2^(a.val+1) := by
      calc
        (2:ℝ) = 2^1 := by norm_num
        _ ≤ 2^(a.val+1) := pow_le_pow_right₀ (by norm_num) (by omega)
    change (3:ℝ)^1/2^(a.val+1) ≤ 2
    apply (div_le_iff₀ (by positivity : (0:ℝ)<2^(a.val+1))).mpr
    norm_num at *
    linarith

def Code.SlopeBound {T G : ℕ} (R : ℝ) : {m : ℕ} → Code T G m → Prop
  | 0,c => AdaptiveRestart.scale c.1.val c.2.val ≤ R
  | _m+1,c => AdaptiveRestart.scale c.1.1.val c.1.2.val ≤ R ∧ c.2.2.2.SlopeBound R

noncomputable def Code.stages {T G : ℕ} (R : ℝ) (hR : 0≤R) :
    {m : ℕ} → Code T G m → List CountingStep
  | 0,c => [CountingStep.common c.1.val c.2.val R hR]
  | _m+1,c => CountingStep.common c.1.1.val c.1.2.val R hR ::
      CountingStep.fixed (decodeGap c.2.1).toList (decodeGap c.2.2.1).toList ::
      c.2.2.2.stages R hR

theorem Code.scale_next {T G m : ℕ} (c : Code T G (m+1)) :
    AdaptiveRestart.scale c.leftClock c.leftOdds =
      AdaptiveRestart.scale c.1.1.val c.1.2.val *
      AdaptiveRestart.scale (decodeGap c.2.1).toList.sum (decodeGap c.2.1).toList.length *
      AdaptiveRestart.scale c.2.2.2.leftClock c.2.2.2.leftOdds := by
  simp only [Code.leftClock,Code.leftOdds,scale_add]

/-- Omitted fixed columns cost at most 2 each when the ordinary inverse
slopes telescope over the ENTIRE left prefix. -/
theorem Code.stages_cost {T G m : ℕ} (c : Code T G m) (R : ℝ) (hR : 0≤R)
    (hb : c.SlopeBound R) :
    ((c.stages R hR).map CountingStep.cost).prod ≤
      (2*R)^(m+1) * 2^m / AdaptiveRestart.scale c.leftClock c.leftOdds := by
  induction m with
  | zero =>
    simpa [Code.stages,CountingStep.common,Code.leftClock,Code.leftOdds] using
      common_cost_inverse (AdaptiveRestart.scale_pos c.1.val c.2.val) hb
  | succ m ih =>
    have htail := ih c.2.2.2 hb.2
    have hhead := common_cost_inverse (AdaptiveRestart.scale_pos c.1.1.val c.1.2.val) hb.1
    have hgap := gap_scale_le_two c.2.1
    have htail0 : 0≤((c.2.2.2.stages R hR).map CountingStep.cost).prod := by
      apply List.prod_nonneg
      intro a ha
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp ha
      exact s.cost_nonneg
    have hmul := mul_le_mul hhead htail htail0
      (div_nonneg (mul_nonneg (by norm_num) hR) (AdaptiveRestart.scale_pos _ _).le)
    simp only [Code.stages,List.map_cons,List.prod_cons,CountingStep.common,
      CountingStep.fixed,one_mul]
    apply hmul.trans
    rw [Code.scale_next]
    have ha := AdaptiveRestart.scale_pos c.1.1.val c.1.2.val
    have hg := AdaptiveRestart.scale_pos (decodeGap c.2.1).toList.sum (decodeGap c.2.1).toList.length
    have ht := AdaptiveRestart.scale_pos c.2.2.2.leftClock c.2.2.2.leftOdds
    have hn : 0≤(2*R)^(m+2)*2^m := by positivity
    apply (le_div_iff₀ (mul_pos (mul_pos ha hg) ht)).mpr
    have he : (2*R/AdaptiveRestart.scale c.1.1.val c.1.2.val *
        ((2*R)^(m+1)*2^m/AdaptiveRestart.scale c.2.2.2.leftClock c.2.2.2.leftOdds)) *
        (AdaptiveRestart.scale c.1.1.val c.1.2.val *
          AdaptiveRestart.scale (decodeGap c.2.1).toList.sum (decodeGap c.2.1).toList.length *
          AdaptiveRestart.scale c.2.2.2.leftClock c.2.2.2.leftOdds) =
        ((2*R)^(m+2)*2^m) *
          AdaptiveRestart.scale (decodeGap c.2.1).toList.sum (decodeGap c.2.1).toList.length := by
      rw [show m+2=(m+1)+1 by omega,pow_succ]
      field_simp
      simp only [pow_succ]
      ring
    rw [he,show m+1+1=m+2 by omega,show (2:ℝ)^(m+1)=2^m*2 by rw [pow_succ]]
    nlinarith

/-- The all-contiguous-run good-event interface supplied by the separate
restart/cut argument. It contains no counting or capacity conclusion. -/
def RunBudgets (R : ℝ) (w : List ℕ) : Prop :=
  ∀ p a q : List ℕ, w=p++a++q →
    wordOffset a ≤ R ∧ AdaptiveRestart.scale a.sum a.length ≤ R

theorem RunBudgets.subword {R : ℝ} {w p a q : List ℕ}
    (h : RunBudgets R w) (he : w=p++a++q) : RunBudgets R a := by
  intro r b s hb
  apply h (p++r) b (s++q)
  rw [he,hb]
  simp only [List.append_assoc]

theorem Code.realizes_slope_bound {T G m : ℕ} {c : Code T G m} {w v : List ℕ}
    {R : ℝ} (h : c.Realizes w v) (hb : RunBudgets R w) : c.SlopeBound R := by
  induction m generalizing w v with
  | zero =>
    obtain ⟨_,hs,hj⟩ := h
    simpa only [Code.SlopeBound,hs,hj] using (hb [] w [] (by simp)).2
  | succ m ih =>
    obtain ⟨a,p,q,hs,hj,ht,rfl,rfl⟩ := h
    constructor
    · simpa only [hs,hj] using (hb [] a ((decodeGap c.2.1).toList++p) (by simp)).2
    · apply ih ht
      apply hb.subword (p := a++(decodeGap c.2.1).toList) (q := [])
      simp only [List.append_nil,List.append_assoc]

theorem affine_split (p q : List ℕ) {x z : ℕ} (h : AffineWord (p++q) x z) :
    ∃ y, AffineWord p x y ∧ AffineWord q y z := by
  induction p generalizing x with
  | nil => exact ⟨x,.nil x,h⟩
  | cons a p ih =>
    cases h with
    | cons hs ht =>
      obtain ⟨y,hp,hq⟩ := ih ht
      exact ⟨y,.cons hs hp,hq⟩

/-- The encoded frame acts on actual states through the accepted counting
transitions. Endpoint oddness is derived backwards through positive words. -/
theorem Code.stages_accepts {T G m : ℕ} {c : Code T G m} {w w' : List ℕ}
    {R : ℝ} (hR : 0≤R) (h : c.Realizes w w') (hb : RunBudgets R w)
    (hp : ∀ a∈w,0<a) (hp' : ∀ a∈w',0<a)
    (v o : ℕ×ℕ) (hl : AffineWord w v.1 o.1) (hr : AffineWord w' v.2 o.2)
    (ho : Odd o.1) : (chain (c.stages R hR)).accepts v o := by
  induction m generalizing w w' v o with
  | zero =>
    obtain ⟨rfl,hs,hj⟩ := h
    exact ⟨o,⟨⟨w,hp,hs,hj,hl,hr,(hb [] w [] (by simp)).1⟩,ho⟩,rfl⟩
  | succ m ih =>
    obtain ⟨a,p,q,hs,hj,ht,rfl,rfl⟩ := h
    have hl' : AffineWord (a++((decodeGap c.2.1).toList++p)) v.1 o.1 := by
      simpa only [List.append_assoc] using hl
    have hr' : AffineWord (a++((decodeGap c.2.2.1).toList++q)) v.2 o.2 := by
      simpa only [List.append_assoc] using hr
    obtain ⟨x,hax,hrest⟩ := affine_split a _ hl'
    obtain ⟨y,hay,hrest'⟩ := affine_split a _ hr'
    obtain ⟨u,hlu,hpword⟩ := affine_split (decodeGap c.2.1).toList p hrest
    obtain ⟨z,hrz,hqword⟩ := affine_split (decodeGap c.2.2.1).toList q hrest'
    have hap : ∀ e∈a,0<e := fun e he => hp e (by simp [he])
    have hpp : ∀ e∈p,0<e := fun e he => hp e (by simp [he])
    have hqp : ∀ e∈q,0<e := fun e he => hp' e (by simp [he])
    have hx : Odd x := FirstHitOddWords.positive_affineWord_source_odd hrest
      (by
        intro e he
        apply hp e
        simp only [List.mem_append] at *
        tauto) ho
    have htbudget : RunBudgets R p := hb.subword
      (p := a++(decodeGap c.2.1).toList) (q := []) (by simp [List.append_assoc])
    have hac := (hb [] a ((decodeGap c.2.1).toList++p) (by simp)).1
    have htail := ih ht htbudget hpp hqp (u,z) o hpword hqword ho
    exact ⟨(x,y),⟨⟨a,hap,hs,hj,hax,hay,hac⟩,hx⟩,
      ⟨(u,z),⟨hlu,hrz⟩,htail⟩⟩

end CollatzConjecture.HV06WitnessFrames
