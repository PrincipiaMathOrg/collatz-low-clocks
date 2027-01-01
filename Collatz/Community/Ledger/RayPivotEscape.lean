import Collatz.Community.Ledger.Ray29Pinned
import Collatz.Community.Ledger.RayPackedTarget

/-! Two witnesses with disjoint helper indices survive an arbitrary one-row
deletion. The chosen row need not be funded. Applications use the original
ray-40 stock on the two distinct buyer −1 progressions. -/
namespace CollatzConjecture.RayPivotEscape
open NativeUpperPathAPI
set_option maxRecDepth 65000
set_option maxHeartbeats 60000000
set_option Elab.async false

def exceptRow (a : Array Form) (e : ℕ) (P : ℕ → Prop) (x : ℕ) :=
  ∀ i : Fin a.size, i.val≠e → 0<a[i].a ∧ Q P (value a[i] x)

def rows (w : List ℕ) := w.map fun i=>i/2

theorem avoid_pay {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {a : Array Form} {r h : ℕ} {f g : Form} {w : List ℕ}
    (ok : check a r h g f w=true) (z e : ℕ) (free : e ∉ rows w)
    (fund : exceptRow a e P (r+2^h*z)) :
    P (value f (r+2^h*z)) ↔ P (value g (r+2^h*z)) := by
  induction w generalizing f with
  | nil => exact agree inv (of_decide_eq_true ok) z
  | cons j rest ih =>
    simp only [rows,List.map_cons,List.mem_cons,not_or] at free
    by_cases bound : j/2 < a.size
    · simp only [check,dite_eq_left bound,Bool.and_eq_true,decide_eq_true_eq] at ok
      have good:=fund ⟨j/2,bound⟩ (Ne.symm free.1)
      have cross (b : Bool) :
          P (value (side b a[j/2]) (r+2^h*z)) ↔ P (value (side (!b) a[j/2]) (r+2^h*z)) := by
        have pos : 0<a[j/2].a:=good.1
        cases b
        · simpa [side,upper_value pos] using good.2
        · simpa [side,upper_value pos] using good.2.symm
      exact (agree inv ok.1 z).trans ((cross _).trans (ih ok.2 free.2))
    · simp [check,bound] at ok

def twin (a : Array Form) (r h : ℕ) (f : Form) (u v : List ℕ) : Bool :=
  check a r h (upper f) f u && check a r h (upper f) f v &&
  (rows u).all fun i=> !(rows v).contains i

theorem choose {a : Array Form} {r h : ℕ} {f : Form} {u v : List ℕ}
    (good : twin a r h f u v=true) (e : ℕ) :
    ∃ w : List ℕ, e ∉ rows w ∧ check a r h (upper f) f w = true := by
  simp only [twin,Bool.and_eq_true] at good
  by_cases h : e ∈ rows u
  · have q := List.all_eq_true.mp good.2 e h
    exact ⟨v,by simpa using q,good.1.2⟩
  exact ⟨u,h,good.1.1⟩

theorem robust {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {a : Array Form} {r h : ℕ} {f : Form} {u v : List ℕ} (pos : 0<f.a)
    (good : twin a r h f u v=true) (e z : ℕ)
    (fund : exceptRow a e P (r+2^h*z)) : Q P (value f (r+2^h*z)) := by
  obtain ⟨_,free,ok⟩:=choose good e
  have q:=avoid_pay inv ok z e free fund
  rw [upper_value pos] at q
  exact q

open RayPackedForms (buyer pool)
def X : ℕ := 446968
def Y : ℕ := 1071946314

theorem labels : Ray29Pinned.point 0 0 buyer=40125677255 ∧
    Ray29Pinned.point 1 0 buyer=40125677255+3^22 ∧
    Ray29Pinned.point 0 0 (upper buyer)=120377031761 ∧
    Ray29Pinned.point 1 0 (upper buyer)=120377031761+3^23 := by decide +kernel

theorem residueX : X<2^20 ∧ 2^20 ∣ 40125677255+3^22*X+1 := by decide +kernel
theorem residueY : Y<2^31 ∧ 2^31 ∣ 120377031761+3^23*Y+1 := by decide +kernel

open Ray29SecondFast (numer exact_match)

def fast (l : ℕ → Option Form) (r h : ℕ) (last cur : Form) : List ℕ → Bool
  | [] => numer r h cur last
  | j::w =>
    match l (j/2) with
    | none => false
    | some f =>
      let b:=j%2==1
      numer r h cur (side b f) && fast l r h last (side (!b) f) w

theorem sound_fast {l : List Form} {r h : ℕ} {last cur : Form} {w : List ℕ}
    (hgood : fast (fun i=>l[i]?) r h last cur w = true) :
    check l.toArray r h last cur w = true := by
  induction w generalizing cur with
  | nil => exact decide_eq_true (exact_match hgood)
  | cons j w ih =>
    by_cases bound : j/2 < l.length
    · have bound' : j/2 < l.toArray.size:=by simpa using bound
      simp only [fast,List.getElem?_eq_getElem bound,Bool.and_eq_true] at hgood
      simp only [check,dite_eq_left bound',List.getElem_toArray,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨exact_match hgood.1,ih hgood.2⟩
    · simp [fast,List.getElem?_eq_none (by omega : l.length≤j/2)] at hgood

theorem paired {l : List Form} {r h : ℕ} {f : Form} {u v : List ℕ}
    (a : fast (fun i=>l[i]?) r h (upper f) f u=true) (b : fast (fun i=>l[i]?) r h (upper f) f v=true)
    (c : (rows u).all (fun i=> !(rows v).contains i)=true) :
    twin l.toArray r h f u v = true := by
  unfold twin
  rw [sound_fast a,sound_fast b,c]
  rfl

open RayPacked (batch0 batch1 batch2 count0 count1 Entry)
def lookup (i : ℕ) : Option Form :=
  (if i<1728 then batch0[i]? else if i<3456 then batch1[i-1728]? else batch2[i-3456]?).map Entry.form

theorem identify : (fun i : ℕ=>RayPackedForms.forms[i]?) = lookup := by
  funext i
  have l0:=count0
  have combined : (batch0++batch1).length=3456 := by rw [List.length_append,count0,count1]
  change (((batch0++batch1)++batch2).map Entry.form)[i]?=_
  rw [List.getElem?_map]
  unfold lookup
  by_cases lo : i<3456
  · rw [List.getElem?_append_left (show i<(batch0++batch1).length by omega),ite_eq_left lo]
    by_cases small : i<1728
    · rw [List.getElem?_append_left (show i<batch0.length by omega),ite_eq_left small]
    · rw [List.getElem?_append_right (show batch0.length ≤ i by omega),count0,ite_eq_right small]
  · rw [List.getElem?_append_right (show (batch0++batch1).length ≤ i by omega),combined,
        ite_eq_right (by omega : ¬i<1728),ite_eq_right lo]

theorem doubleX : twin pool X 20 buyer [10,62]
    [0,48,9860,2379,2023,2020,2269,2499,2503,3669,9070,1243,1070,747] = true := by
  apply paired (l:=RayPackedForms.forms)
  · rw [identify]; decide +kernel
  · rw [identify]; decide +kernel
  · decide +kernel
theorem doubleY : twin pool Y 31 buyer [0,190,547,7283,635]
    [3,449,511,9153,629] = true := by
  apply paired (l:=RayPackedForms.forms)
  · rw [identify]; decide +kernel
  · rw [identify]; decide +kernel
  · decide +kernel

theorem survivesX {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (e z : ℕ)
    (fund : exceptRow pool e P (X+2^20*z)) : Q P (value buyer (X+2^20*z)) :=
  robust inv (by decide +kernel) doubleX e z fund

theorem survivesY {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (e z : ℕ)
    (fund : exceptRow pool e P (Y+2^31*z)) : Q P (value buyer (Y+2^31*z)) :=
  robust inv (by decide +kernel) doubleY e z fund

#print axioms avoid_pay
#print axioms choose
#print axioms robust
#print axioms labels
#print axioms doubleX
#print axioms doubleY
#print axioms survivesX
#print axioms survivesY
end CollatzConjecture.RayPivotEscape
