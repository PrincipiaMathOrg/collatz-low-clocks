import Mathlib

/-!
# An inverse comparison with correction below seven

An entry (m,d,L) means that the competitor costs m fewer divisions,
the reference start minus 2^m times the competitor is d, and the
correction of the reference is greater than L/64.  Negative m uses
a separate linear bound.  The return check includes the entire range
of negative m from which one step can cross back to nonnegative m.
-/

namespace CollatzConjecture.OddSeven

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

abbrev Row := ℤ × ℤ × ℤ

def rows : List Row :=
  [(0,-4,320), (0,-2,192), (0,0,64), (0,2,106), (0,4,158), (0,6,206),
   (0,8,281), (0,10,341), (0,12,390),
   (1,-3,320), (1,-1,192), (1,1,64), (1,3,162), (1,5,158),
   (1,7,232), (1,9,281), (1,11,396),
   (2,-1,320), (2,1,192), (2,5,237), (2,7,206), (2,9,362), (2,13,390),
   (3,5,192), (3,9,277), (4,17,390)]

def pow (i : ℤ) : ℤ := 2 ^ i.toNat

/-- A finite state or a cone entry with m=-1,-2,-3.  The middle field
here is eight times the discrepancy, including for negative m. -/
def entry (m q l : ℤ) : Prop :=
  (∃ d, (m,d,l) ∈ rows ∧ q=8*d) ∨
  (-55 ≤ q ∧ q ≤ 111 ∧ ((m = -1 ∧ q%8=4) ∨ (m = -2 ∧ q%4=2) ∨
    (m = -3 ∧ q%2=1)) ∧ l=max 64 (4*q))

def land (j d a : ℤ) : Bool :=
  rows.any fun r =>
    decide (r.1 = j ∧ r.2.1 = d ∧
       (3*r.2.2 ≤ a ∨ r.2.2 ≤ 64*(pow j-d)))

def checks (m q l : ℤ) (e j : ℕ) : Bool :=
  let t : ℤ := 2^e
  let a := 64+t*l
  let n := t*q+8*(2^j-1)
  let d := n/24
  if (j:ℤ) < m+e ∧ a<1344 ∧ n%24=0 ∧
      d%2=(if j=0 then 0 else 1) ∧ (2:ℤ)^j-d<7
  then land j d a else true

def checksAll (m q l : ℤ) : Bool :=
  [1,2,3,4].all fun e : ℕ => (List.range 8).all fun j => checks m q l e j

def negative (m q : ℤ) : Bool :=
  if (m = -1 ∧ q%8=4) ∨ (m = -2 ∧ q%4=2) ∨ (m = -3 ∧ q%2=1)
  then checksAll m q (max 64 (4*q)) else true

def outward (r : Row) : Bool :=
  [1,2,3,4].all fun e : ℕ =>
    let t : ℤ := 2^e
    let a := 64+t*r.2.2
    decide (a≥1344 ∨ (t*r.2.1-1)%3=0 ∨ 64*(2*t*r.2.1-1) ≤ 4*a)

theorem inside : (rows.all fun r => checksAll r.1 (8*r.2.1) r.2.2) = true := by
  decide +kernel

theorem returning :
    ([-1,-2,-3].all fun m : ℤ =>
      (List.range 167).all fun i => negative m ((i:ℤ)-55)) = true := by
  decide +kernel

theorem leaving : rows.all outward = true := by
  decide +kernel

theorem row_bounds {m d l : ℤ} (h : (m,d,l) ∈ rows) :
    0 ≤ m ∧ m ≤ 4 ∧ l ≥ 64 ∧ d ≤ 17 ∧ (m=4 → d=17 ∧ l=390) := by
  have c : (rows.all fun r =>
    decide (0 ≤ r.1 ∧ r.1 ≤ 4 ∧ r.2.2 ≥ 64 ∧ r.2.1 ≤ 17 ∧
      (r.1=4 → r.2.1=17 ∧ r.2.2=390))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp c _ h)

theorem entry_check {m q l : ℤ} (h : entry m q l) :
    checksAll m q l = true := by
  rcases h with ⟨d,hr,rfl⟩ | ⟨h₁,h₂,h₃,rfl⟩
  · exact List.all_eq_true.mp inside _ hr
  have hm : m ∈ ([-1,-2,-3] : List ℤ) := by simp; omega
  have hi : (q+55).toNat ∈ List.range 167 := List.mem_range.mpr (by omega)
  have a := List.all_eq_true.mp (List.all_eq_true.mp returning _ hm) _ hi
  have he : (((q+55).toNat:ℤ)-55)=q := by omega
  rw [he] at a
  simpa [negative,h₃] using a

theorem step_check {m q l d : ℤ} {e j : ℕ} (h : entry m q l)
    (he : 0 < e) (he' : e ≤ 4) (hj : (j:ℤ) < m+e)
    (ha : 64+(2:ℤ)^e*l<1344)
    (hn : (2:ℤ)^e*q+8*(2^j-1)=24*d)
    (hd : d%2=(if j=0 then 0 else 1)) (hk : (2:ℤ)^j-d<7) :
    ∃ v, ((j:ℤ),d,v) ∈ rows ∧
      (3*v≤64+(2:ℤ)^e*l ∨ v≤64*((2:ℤ)^j-d)) := by
  have hm : m≤4 := by
    rcases h with ⟨b,hb,_⟩ | ⟨_,_,h',_⟩
    · exact (row_bounds hb).2.1
    · omega
  have em : e ∈ ([1,2,3,4] : List ℕ) := by simp; omega
  have jm : j ∈ List.range 8 := List.mem_range.mpr (by omega)
  have c := List.all_eq_true.mp (List.all_eq_true.mp (entry_check h) _ em) _ jm
  have div : 24*d/24=d := by omega
  have rem : 24*d%24=0 := by omega
  have good : land j d (64+(2:ℤ)^e*l) = true := by
    simpa only [checks, hn, div, rem, hj, ha, hd, hk, and_self, ite_true] using c
  obtain ⟨⟨u,b,v⟩,hu,hit⟩ := List.any_eq_true.mp good
  have hh : u=j ∧ b=d ∧ (3*v≤64+(2:ℤ)^e*l ∨ v≤64*(pow j-d)) :=
    of_decide_eq_true hit
  rcases hh with ⟨rfl,rfl,ok⟩
  exact ⟨v,hu,by simpa [pow] using ok⟩

theorem step_out {m d l : ℤ} {e : ℕ} (h : (m,d,l) ∈ rows)
    (he : 0<e) (he' : e≤4)
    (ha : 64+(2:ℤ)^e*l<1344) (ht : ((2:ℤ)^e*d-1)%3≠0) :
    64*(2*(2:ℤ)^e*d-1)≤4*(64+(2:ℤ)^e*l) := by
  have em : e ∈ ([1,2,3,4] : List ℕ) := by simp; omega
  have c := List.all_eq_true.mp (List.all_eq_true.mp leaving _ h) _ em
  have z : (64+(2:ℤ)^e*l≥1344 ∨ ((2:ℤ)^e*d-1)%3=0 ∨
      64*(2*(2:ℤ)^e*d-1)≤4*(64+(2:ℤ)^e*l)) := of_decide_eq_true c
  exact (z.resolve_left (by omega)).resolve_left ht

#print axioms inside
#print axioms returning
#print axioms leaving
#print axioms row_bounds
#print axioms step_check
#print axioms step_out

end CollatzConjecture.OddSeven
