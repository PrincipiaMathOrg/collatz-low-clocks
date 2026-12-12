import Collatz.Community.Ledger.LaneSevenDirect

namespace CollatzConjecture.KeptPairTile
open Function LaneSevenDirect
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

structure Tile where
  r : ℕ
  j : ℕ
  b : ℕ
  s : ℕ
  deriving DecidableEq

def Clear (x y j : ℕ) := ∀ i, i < j →
  shortcutStep^[i] x ≠ shortcutStep^[i] y ∧ 9*shortcutStep^[i] x ≠ shortcutStep^[i] y+1

def Path (x y j X Y : ℕ) := Clear x y j ∧ shortcutStep^[j] x=X ∧ shortcutStep^[j] y=Y

theorem Path.join {x y j X Y l u v : ℕ} (a : Path x y j X Y) (b : Path X Y l u v) :
    Path x y (j+l) u v := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    by_cases e : i < j
    · exact a.1 i e
    rw [show i=i-j+j by omega,iterate_add_apply,iterate_add_apply,a.2.1,a.2.2]
    exact b.1 _ (by omega)
  · rw [Nat.add_comm,iterate_add_apply,a.2.1,b.2.1]
  · rw [Nat.add_comm,iterate_add_apply,a.2.2,b.2.2]

def apart (a b c d : ℕ) : Prop := (a<c ∧ b≤d) ∨ (c<a ∧ d≤b)
instance (a b c d : ℕ) : Decidable (apart a b c d) := by unfold apart;infer_instance

theorem apart.ne {a b c d : ℕ} (h : apart a b c d) (u : ℕ) : a+b*u≠c+d*u := by
  rcases h with ⟨e,f⟩|⟨e,f⟩
  · exact (Nat.add_lt_add_of_lt_of_le e (Nat.mul_le_mul_right u f)).ne
  · exact (Nat.add_lt_add_of_lt_of_le e (Nat.mul_le_mul_right u f)).ne'

def slope (j i x a : ℕ) := shortcutSlope i x*(a*2^j/2^i)

def valid (a b c : ℕ) (t : Tile) : Bool :=
  let y:=a*t.r+b
  decide (t.r < 2^t.j ∧ t.s%2=1 ∧ shortcutStep^[t.j] t.r=t.b ∧
    shortcutStep^[t.j] y=t.b+c ∧ slope t.j t.j t.r 1=t.s ∧ slope t.j t.j y a=t.s) &&
  (List.range t.j).all fun i =>
    let l:=shortcutStep^[i] t.r
    let h:=shortcutStep^[i] y
    let s:=slope t.j i t.r 1
    let d:=slope t.j i y a
    decide (apart l s h d ∧ apart (9*l) (9*s) (h+1) d)

theorem run {a b c : ℕ} {t : Tile} (h : valid a b c t=true) (u : ℕ) :
    Path (t.r+2^t.j*u) (a*(t.r+2^t.j*u)+b) t.j (t.b+t.s*u) ((t.b+t.s*u)+c) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  obtain ⟨⟨_,_,xl,xh,sl,sh⟩,ok⟩:=h
  have form (i : ℕ) (hi : i≤t.j) :
      shortcutStep^[i] (t.r+2^t.j*u)=shortcutStep^[i] t.r+slope t.j i t.r 1*u ∧
      shortcutStep^[i] (a*(t.r+2^t.j*u)+b)=shortcutStep^[i] (a*t.r+b)+slope t.j i (a*t.r+b) a*u := by
    have dv:=Nat.pow_dvd_pow 2 hi
    unfold slope
    rw [one_mul,along _ _ _ _ dv,show a*(t.r+2^t.j*u)+b=a*t.r+b+(a*2^t.j)*u by ring,
      along _ _ _ _ (dvd_mul_of_dvd_right dv a)]
    exact ⟨rfl,rfl⟩
  constructor
  · intro i hi
    obtain ⟨x,y⟩:=form i hi.le
    rw [x,y,mul_add,←mul_assoc,add_right_comm _ (_*u) 1]
    exact ⟨(ok i hi).1.ne u,(ok i hi).2.ne u⟩
  obtain ⟨x,y⟩:=form t.j le_rfl
  rw [x,y,xl,xh,sl,sh,add_right_comm t.b c]
  exact ⟨rfl,rfl⟩

def entries : List Tile := [⟨2296,13,205,729⟩,
  ⟨2936,13,262,729⟩,
  ⟨5080,13,151,243⟩,
  ⟨5176,13,154,243⟩,
  ⟨56,14,1,243⟩,
  ⟨1528,14,205,2187⟩,
  ⟨2776,14,124,729⟩,
  ⟨3384,14,151,729⟩,
  ⟨3448,14,154,729⟩,
  ⟨4056,14,181,729⟩,
  ⟨7416,14,991,2187⟩,
  ⟨8504,14,379,729⟩]
theorem entries_ok {t : Tile} (h : t∈entries) : valid 3 2 1 t=true ∧ 13≤t.j ∧ t.r%4=0 := by
  have test : entries.all (fun u => valid 3 2 1 u && decide (13≤u.j ∧ u.r%4=0))=true := by decide +kernel
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using List.all_eq_true.mp test t h

def loops : List Tile := [⟨1,2,1,3⟩,
  ⟨3,5,1,9⟩]
theorem loops_ok {t : Tile} (h : t∈loops) : valid 1 1 1 t=true ∧ 2≤t.j ∧ t.r%1=0 := by
  have test : loops.all (fun u => valid 1 1 1 u && decide (2≤u.j ∧ u.r%1=0))=true := by decide +kernel
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using List.all_eq_true.mp test t h

def exits : List Tile := [⟨4,3,2,3⟩,
  ⟨2,4,2,9⟩,
  ⟨22,5,20,27⟩,
  ⟨14,6,20,81⟩]
theorem exits_ok {t : Tile} (h : t∈exits) : valid 1 1 0 t=true ∧ 3≤t.j ∧ t.r%1=0 := by
  have test : exits.all (fun u => valid 1 1 0 u && decide (3≤u.j ∧ u.r%1=0))=true := by decide +kernel
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using List.all_eq_true.mp test t h

#print axioms run
#print axioms entries_ok
#print axioms loops_ok
#print axioms exits_ok
end CollatzConjecture.KeptPairTile
