import Collatz.Community.Ledger.WalletGraphPhysicalClocks
import Collatz.Community.Ledger.WalletAffineGermColor
import Collatz.Community.Ledger.RayComponentReduction
namespace CollatzConjecture.WalletGermComponents
open RayComponentCore
open AffineMergeChecker (Aff)
open WalletAffineGermColor (shade)
open NativeUpperPathAPI (Form upper)
attribute [local instance] lexOrd

def Matches (K : Label→Prop) (e : Edge) := K e.1 ↔ K e.2
def Consistent (K : Label→Prop) (m : Links) :=∀ a b,m[a]?=some b→Matches K (a,b)
def Known (K : Label→Prop) (es : List Edge) :=∀ e∈es,Matches K e
variable {K : Label→Prop} {m : Links} {es : List Edge}

theorem Consistent.find_sound (ok : Consistent K m) (a : Label) (n : ℕ) :
    K a ↔ K (find m a n) := by
  induction n generalizing a with
  | zero => exact Iff.rfl
  | succ n ih =>
    cases h : m[a]? with
    | none => simp only [find,h]
    | some b =>
      rw [find,h]
      exact (ok a b h).trans (ih b)

theorem Consistent.join_sound (ok : Consistent K m) {e : Edge} (h : Matches K e) :
    Consistent K (join m e) := by
  unfold join
  dsimp only
  split
  · exact ok
  intro a b eq
  rw [Std.TreeMap.getElem?_insert] at eq
  split at eq
  · rename_i he
    have ha := Std.LawfulEqCmp.eq_of_compare he
    have hb := Option.some.inj eq
    subst a b
    exact (ok.find_sound _ _).symm.trans (h.trans (ok.find_sound _ _))
  · exact ok a b eq

theorem Known.merge_sound (h : Known K es) : Consistent K (merge es) := by
  have go (xs : List Edge) (hx : Known K xs) (q : Links) (hq : Consistent K q) :
      Consistent K (xs.foldl join q) := by
    induction xs generalizing q with
    | nil => exact hq
    | cons e xs ih =>
      exact ih (fun u hu => hx u (List.mem_cons_of_mem e hu)) _
        (hq.join_sound (hx e (List.mem_cons_self ..)))
  exact go es h ∅ (by intro a b eq; simp at eq)

theorem Consistent.compress (h : Consistent K m) : Known K m.toList := by
  rintro ⟨a,b⟩ mem
  exact h a b (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem)


def aff (q : Label) : Aff :=⟨q.1,q.2⟩
def ink (E : ℤ→Prop) (d t : ℕ) (a : Label) :=0<a.2 ∧ shade E d (aff a) t

private theorem adv_eq (x : Label) (ev : x.2%2=0) : aff (advance x)=(aff x).step :=by
  have e : 3*x.2/2=3*(x.2/2) :=by omega
  rcases x with ⟨a,s⟩
  dsimp only at ev e
  unfold advance;rw [ite_eq_left ev]
  unfold aff AffineMergeChecker.Aff.step
  simp only
  split <;> simp_all

theorem advance_ink (E : ℤ→Prop) (d t : ℕ) (a : Label) :
    ink E d t (advance a) ↔ ink E d t a :=by
  by_cases ev : a.2%2=0
  · have eq:=adv_eq a ev
    by_cases p : 0<a.2
    · have pr : 0<(advance a).2 :=by
        change 0<(aff (advance a)).s;rw [eq]
        exact (WalletAffineClockGrade.step_grade _ p ev).1
      simp only [ink,pr,p,true_and,eq]
      exact WalletAffineGermColor.step E d _ p ev t
    · have zero : a.2=0 :=by omega
      have zp : (advance a).2=0 :=by unfold advance;rw [ite_eq_left ev];split <;> simp [zero]
      simp [ink,zero,zp]
  · rw [show advance a=a by simp [advance,ev]]

private theorem child_ink (E : ℤ→Prop) (d r t : ℕ) (x : Label) :
    ink E (d+1) t (child r x) ↔ ink E d (r+2*t) x :=by
  unfold child;rw [advance_ink]
  by_cases p : 0<x.2
  · have pr : 0<(restrict r x).2 :=by change 0<2*x.2;omega
    simp only [ink,p,pr,true_and]
    exact WalletAffineGermColor.sub E d (aff x) p r t
  · have zero : x.2=0 :=by omega
    simp [ink,restrict,zero]

theorem verify_colors (E : ℤ→Prop) {n d z : ℕ} {goal : Edge} {es : List Edge}
    (ok : verify n goal es=true) (paid : Known (ink E d z) es) : Matches (ink E d z) goal :=by
  induction n generalizing z d es goal with
  | zero=>
    rw [verify] at ok;split at ok
    · rename_i hit;exact (paid.merge_sound.find_sound goal.1 128).trans
        (by rw [eq_of_beq hit];exact (paid.merge_sound.find_sound _ _).symm)
    · contradiction
  | succ n ih=>
    rw [verify] at ok;dsimp only at ok;split at ok
    · rename_i hit;exact (paid.merge_sound.find_sound goal.1 128).trans
        (by rw [eq_of_beq hit];exact (paid.merge_sound.find_sound _ _).symm)
    · obtain ⟨ev,od⟩:=Bool.and_eq_true_iff.mp ok
      have go (r t : ℕ) (addr : z=r+2*t)
          (passage : verify n (lower r goal) ((merge es).toList.map (lower r))=true) :
          Matches (ink E d z) goal :=by
        subst z
        have same (e : Edge) : Matches (ink E (d+1) t) (lower r e) ↔ Matches (ink E d (r+2*t)) e :=
          iff_congr (child_ink E d r t e.1) (child_ink E d r t e.2)
        apply (same goal).mp
        apply ih passage
        intro f mem;obtain ⟨e,inside,rfl⟩:=List.mem_map.mp mem
        exact (same e).mpr (paid.merge_sound.compress _ inside)
      by_cases even : z%2=0
      · exact go 0 (z/2) (by omega) ev
      · exact go 1 (z/2) (by omega) od

theorem norm_ink (E : ℤ→Prop) (d t : ℕ) (x : Label) (n : ℕ) :
    ink E d t (norm x n) ↔ ink E d t x :=by
  induction n generalizing x with
  | zero=>rfl
  | succ n ih=>exact (ih (advance x)).trans (advance_ink ..)

def asAff (f : Form) : Aff :=⟨f.a,f.s⟩

private theorem link_ink (E : ℤ→Prop) (d t : ℕ) (f : Form) (pos : 0<f.s) :
    Matches (ink E d t) (link f) ↔ (shade E d (asAff f) t ↔ shade E d (asAff f).nine t) :=by
  unfold Matches link vertex
  simp only [norm_ink]
  change ((0<f.s ∧ _) ↔ (0<9*f.s ∧ _)) ↔ _
  rw [and_iff_right pos,and_iff_right (by omega : 0<9*f.s)]
  rfl

theorem necessity (E : ℤ→Prop) (z : ℕ) {depth : ℕ} {f : Form} {fs : List Form}
    (pos : 0<f.s) (ok : verify depth (link f) (fs.map link)=true)
    (donors : ∀ g∈fs,0<g.s ∧ (shade E 0 (asAff g) z ↔ shade E 0 (asAff g).nine z)) :
    shade E 0 (asAff f) z ↔ shade E 0 (asAff f).nine z :=by
  apply (link_ink E 0 z f pos).mp;apply verify_colors E ok
  intro e mem;obtain ⟨g,h,rfl⟩:=List.mem_map.mp mem
  exact (link_ink E 0 z g (donors g h).1).mpr (donors g h).2

#print axioms verify_colors
#print axioms necessity
end CollatzConjecture.WalletGermComponents
