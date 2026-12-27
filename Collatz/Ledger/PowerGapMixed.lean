import Collatz.Ledger.PowerGapSplice

/-!
# A mixed language with independently unbounded gaps

The letters in the input are actual odd gaps. The two states 9 and 36 label
the slopes 7/9 and 7/36 at block boundaries. The conclusion holds separately
for the two kinds of least failure on the original 13/12 price.
-/

namespace CollatzConjecture.PowerGapWords
open PowerGapClocks
open CatalanDimerPartner (Bad Least price)
set_option maxHeartbeats 5200000
set_option maxRecDepth 62000

inductive Tile : ℕ → List ℕ → ℕ → Prop
  | fall : Tile 9 [2] 9
  | short : Tile 9 [1,2,2] 9
  | medium : Tile 9 [1,2,1,2,2] 9
  | rise : Tile 9 [1,2,1,2,1,2,2] 9
  | double : Tile 9 [1,1,2,2,1,2,2,1,1,2,2] 9
  | triple : Tile 9 [1,1,2,2,1,2,2,1,1,1,2,2] 9
  | split : Tile 9 [1,1,2,1,2,2] 36
  | four : Tile 9 [1,1,4,1,2,2] 9
  | fall36 : Tile 36 [2] 36
  | single36 : Tile 36 [2,1,2,2,2,2] 36
  | double36 : Tile 36 [2,1,1,2,2,2,2] 36
  | back : Tile 36 [2,1,2,2,2,1,1,2,2,2,1,2,2,2,2,2,2,2] 9
  | any (h : ℕ) (hh : 0 < h) : Tile 9 [1,1,1,2,4,5,h,1,1,2,2,1,2,2] 9
  | plus (h : ℕ) (hh : 0 < h) : Tile 9 [1,1,2,4,2,2+h,1,1,2,2,1,2,2] 9

def Mix (m : ℕ) :=
  ∃ (x d : ℕ → ℕ), x 0=m ∧ d 0=9 ∧ ∀ i, ∃ w, Tile (d i) w (d (i+1)) ∧ Walk (x i) w (x (i+1))

variable {m x a b : ℕ} {w z : List ℕ} {K : Prop → Prop}

theorem Tile.guide (k : Tile a w b) :
    ∃ z, Leg 7 a 7 b w z ∧ (a = 9 → w = [2] ∨ ∃ q t, z=q++t ∧ Cheap q) := by
  cases k with
  | fall => exact ⟨[2],by decide,fun _ => Or.inl rfl⟩
  | short => exact ⟨[1,1,3],by decide,fun _ => Or.inr ⟨[1,1,3],[],rfl,by decide⟩⟩
  | medium => exact ⟨[1,1,2,1,3],by decide,fun _ => Or.inr ⟨[1,1,2,1,3],[],rfl,by decide⟩⟩
  | rise => exact ⟨[1,1,2,1,2,1,3],by decide,fun _ => Or.inr ⟨[1,1,2,1,2,1,3],[],rfl,by decide⟩⟩
  | double => exact ⟨[1,2,1,1,1,1,1,2,1,5,1],by decide,fun _ => Or.inr ⟨[1,2],[1,1,1,1,1,2,1,5,1],rfl,by decide⟩⟩
  | triple => exact ⟨[1,2,1,1,1,1,1,2,1,3,3,1],by decide,fun _ => Or.inr ⟨[1,2],[1,1,1,1,1,2,1,3,3,1],rfl,by decide⟩⟩
  | split => exact ⟨[1,2,1,3,3,1],by decide,fun _ => Or.inr ⟨[1,2],[1,3,3,1],rfl,by decide⟩⟩
  | four => exact ⟨[1,2,3,1,1,3],by decide,fun _ => Or.inr ⟨[1,2],[3,1,1,3],rfl,by decide⟩⟩
  | fall36 => exact ⟨[2],by decide,by simp⟩
  | single36 => exact ⟨[1,3,1,1,1,4],by decide,by simp⟩
  | double36 => exact ⟨[1,1,1,1,3,1,4],by decide,by simp⟩
  | back => exact ⟨[1,3,1,1,1,1,1,1,1,2,1,2,2,1,1,1,5,4],by decide,by simp⟩
  | any h g =>
    exact ⟨_,all_heights g,fun _ => Or.inr ⟨[1,3],[3,1,1,2,1,2,h,2,5,1,2,1],rfl,by decide⟩⟩
  | plus h g =>
    exact ⟨_,offset_heights g,fun _ => Or.inr ⟨[1,2],[1,1,3,1,3,h,2,5,1,2,1],rfl,by decide⟩⟩

/-- A test on an arbitrary first block and live continuation, without any
restriction to the displayed tiles on either part. -/
def Strike (m : ℕ) :=
  ∃ b w q t y, Leg 7 9 7 b w (q++t) ∧ Walk m w y ∧ Live 7 b y ∧ Cheap q

theorem no_strike (a : Least K m) : ¬ Strike m := by
  rintro ⟨_,_,_,_,_,k,l,g,u⟩
  exact cheap_exclude a k l g u

theorem no_first_two (a : Least K m) (k : Walk m [2] x) : False := by
  have h := small a.1
  have p := a.2 x (after_bad a.1 k)
  have g := num_walk k
  norm_num [num,PowerGapMass.mass,C] at g
  unfold price at p
  split_ifs at p <;> omega

theorem no_mix (a : Least K m) : ¬ Mix m := by
  rintro ⟨x,d,h,j,l⟩
  have live (i : ℕ) : Live 7 (d i) (x i) := by
    refine ⟨fun u v y => ∃ k, u=7 ∧ v=d k ∧ y=x k,⟨i,rfl,rfl,rfl⟩,?_⟩
    rintro _ _ _ ⟨k,rfl,rfl,rfl⟩
    obtain ⟨w,t,b⟩ := l k
    obtain ⟨z,f,_⟩ := t.guide
    exact ⟨_,_,w,z,_,f,b,k+1,rfl,rfl,rfl⟩
  obtain ⟨w,t,b⟩ := l 0
  rw [h] at b
  rw [j] at t
  obtain ⟨z,f,e⟩ := t.guide
  rcases e rfl with rfl|⟨q,u,rfl,g⟩
  · exact no_first_two a b
  exact no_strike a ⟨_,_,_,_,_,f,b,live 1,g⟩

def Remaining (K : Prop → Prop) :=
  ∃ m t : ℕ, Least K m ∧ PowerLateMarkers.Separated m ∧
    ¬ PowerGapThirteen.Long m ∧ ¬ PowerGapThirteen.Blocks m ∧
    ¬ Strike m ∧ ¬ Mix m ∧ (m%9=1 → ¬ Long 7 9 m) ∧
    (collatzStep^[t] m % 8 = 5 ∨ collatzStep^[t] m % 8 = 7) ∧
    ∀ j < t, collatzStep^[j] m % 8 ≠ 5 ∧ collatzStep^[j] m % 8 ≠ 7

theorem exact_remaining (K : Prop → Prop) :
    PowerGapThirteen.Remaining K ↔ Remaining K := by
  constructor
  · rintro ⟨m,t,a,s,g,h,l⟩
    exact ⟨m,t,a,s,g,h,no_strike a,no_mix a,seven a,l⟩
  rintro ⟨m,t,a,s,g,h,_,_,_,l⟩
  exact ⟨m,t,a,s,g,h,l⟩

theorem cycles : NoNontrivialCycle ↔ ¬ Remaining (fun b => b) :=
  PowerGapThirteen.cycles.trans (not_congr (exact_remaining _))

theorem escape : NoDivergentOrbit ↔ ¬ Remaining (fun b => ¬b) :=
  PowerGapThirteen.escape.trans (not_congr (exact_remaining _))

#print axioms Tile.guide
#print axioms no_strike
#print axioms no_mix
#print axioms exact_remaining
#print axioms cycles
#print axioms escape

end CollatzConjecture.PowerGapWords
