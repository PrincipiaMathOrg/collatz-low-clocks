import Collatz.Community.Ledger.SignedPacket

/-!
# Opposite discrepancies among adjacent units

A failure at t in one direction forces a failure in the opposite
direction on a short list of affine indices s. All prices are checked
at both the constant and slope. No path in these tables invokes a
prior signed implication, and no orientation switch is used in a path.
-/
namespace CollatzConjecture.SignedPower.UnitDirections
open Packet (Adj)
set_option maxRecDepth 52000
set_option maxHeartbeats 5400000
set_option exponentiation.threshold 8192

def Req (P : ℕ → Prop) (t : ℕ) : Prop := P (1+3*t) → P (2+3*t)

def Cross (P : ℕ → Prop) (t s : ℕ) : Prop :=
  (¬Req P t ∧ ¬Req (fun y => ¬P y) s) ∨
  (¬Req (fun y => ¬P y) t ∧ ¬Req P s)

structure Index where
  r : ℕ
  m : ℕ
  h : ℕ

def atX (f : Index) (x : ℕ) := f.r+f.m*x
def arm (f : Index) (a : ℕ) : Form := ⟨a+3*f.r,3*f.m⟩
def normal (f : Index) (a : ℕ) := run f.h (arm f a)

variable {P : ℕ → Prop} {f s : Index} {x t y k a d U V M : ℕ}
  {p q g : Option Form} {us : List Index}

theorem same (i : Inv P) (w : normal f a=some ⟨t,y⟩) (x : ℕ) :
    P (a+3*atX f x) ↔ P (t+y*x) := by
  have h:=run_ok (f:=arm f a) i w x
  simpa only [val,arm,atX,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc] using h

theorem equivalent {b : ℕ} (i : Inv P) (e : normal f a=normal s b)
    (h : normal s b≠none) (x : ℕ) :
    P (a+3*atX f x) ↔ P (b+3*atX s x) := by
  cases z : normal s b with
  | none => contradiction
  | some v =>
    obtain ⟨t,y⟩:=v
    exact (same i (e.trans z) x).trans (same i z x).symm

def bounded (U V : ℕ) (f s : Index) : Bool :=
  decide (0< s.m ∧ s.r+1≤ U*(f.r+1) ∧ s.m≤ U*f.m ∧
                      f.r+1≤ V*(s.r+1) ∧ f.m≤ V*s.m)

def walk (U V : ℕ) (f : Index) : List Index → Index → Bool
  | [], g => decide (normal g 2=normal f 1 ∧ normal f 1≠none)
  | s::ss,g => bounded U V f s && decide (normal g 2=normal s 1 ∧ normal s 1≠none)
                && walk U V f ss s

theorem bounds (b : bounded U V f s=true) (x : ℕ) :
    atX s x + 1 ≤ U*(atX f x+1) ∧ atX f x+1 ≤ V*(atX s x+1) := by
  simp only [bounded,decide_eq_true_eq] at b
  obtain ⟨_,c,m,e,n⟩:=b
  have j:=Nat.mul_le_mul_right x m
  have k:=Nat.mul_le_mul_right x n
  unfold atX
  simp only [Nat.mul_add,Nat.mul_one] at c e ⊢
  rw [Nat.mul_assoc] at j k
  omega

theorem bound_all {g : Index} (w : walk U V f us g=true)
    (h : s∈us) (x : ℕ) :
    atX s x+1≤ U*(atX f x+1) ∧ atX f x+1≤ V*(atX s x+1) := by
  induction us generalizing g with
  | nil => contradiction
  | cons z zs ih =>
    simp only [walk,Bool.and_eq_true] at w
    rcases List.mem_cons.mp h with rfl|b
    · exact bounds w.1.1 x
    exact ih w.2 b

theorem travel {g : Index} (i : Inv P) (w : walk U V f us g=true)
    (x : ℕ) (h : ∀ s∈us, Req P (atX s x)) :
    P (2+3*atX g x) → P (1+3*atX f x) := by
  induction us generalizing g with
  | nil =>
    simp only [walk,decide_eq_true_eq] at w
    exact (equivalent i w.1 w.2 x).mp
  | cons z zs ih =>
    simp only [walk,Bool.and_eq_true,decide_eq_true_eq] at w
    intro c
    exact ih w.2 (fun s l => h s (List.mem_cons_of_mem z l))
      (h z (by simp) ((equivalent i w.1.2.1 w.1.2.2 x).mp c))

theorem opposite (i : Inv P) (w : walk U V f us f=true)
    (x : ℕ) (z : ¬Adj P (atX f x)) :
    ∃ s∈us, Cross P (atX f x) (atX s x) := by
  classical
  by_cases r : Req P (atX f x)
  · have h : ¬Req (fun y => ¬P y) (atX f x) := by
      intro m
      exact z ⟨r,fun b => Classical.byContradiction fun a => m a b⟩
    by_contra no
    have a : ∀ s∈us, Req P (atX s x) := fun s l =>
      Classical.byContradiction fun b => no ⟨s,l,.inr ⟨h,b⟩⟩
    exact z ⟨r,travel i w x a⟩
  by_contra no
  have a : ∀ s∈us, Req (fun y => ¬P y) (atX s x) := fun s l =>
    Classical.byContradiction fun b => no ⟨s,l,.inl ⟨r,b⟩⟩
  exact r (fun p => Classical.byContradiction fun q => travel (inv_neg i) w x a q p)


inductive Tree where
  | leaf (xs : List Index)
  | bit (x y : Tree)
  | trit (x y z : Tree)

def child (f : Index) (k j : ℕ) : Index :=
  ⟨f.r+f.m*j,f.m*k,if k=2 then f.h+1 else f.h⟩

def checkTree (U V M : ℕ) : Tree → Index → Bool
  | .leaf xs,f => decide (xs.length≤ M) && walk U V f xs f
  | .bit a b,f => checkTree U V M a (child f 2 0) && checkTree U V M b (child f 2 1)
  | .trit a b c,f => checkTree U V M a (child f 3 0) &&
    checkTree U V M b (child f 3 1) && checkTree U V M c (child f 3 2)

def offers : Tree → ℕ → List ℕ
  | .leaf xs,x => xs.map (fun v => atX v x)
  | .bit a b,x => if x%2=0 then offers a (x/2) else offers b (x/2)
  | .trit a b c,x => if x%3=0 then offers a (x/3) else
      if x%3=1 then offers b (x/3) else offers c (x/3)

def Data (U V M : ℕ) (t : ℕ) (ws : List ℕ) :=
  ws.length≤ M ∧
  (∀ s∈ws, s+1≤ U*(t+1) ∧ t+1≤ V*(s+1)) ∧
  ∀ P, Inv P → ¬Adj P t → ∃ s∈ws, Cross P t s

theorem at_child (f : Index) (_r : 0< k) (v : x%k=j) :
    atX (child f k j) (x/k)=atX f x := by
  unfold atX child
  simp only [Nat.mul_assoc,Nat.add_assoc,←Nat.mul_add]
  rw [←v,Nat.mod_add_div]

variable {tree : Tree}

theorem certify (a : checkTree U V M tree f=true) (x : ℕ) :
    Data U V M (atX f x) (offers tree x) := by
  induction tree generalizing x f with
  | leaf xs =>
    simp only [checkTree,Bool.and_eq_true,decide_eq_true_eq] at a
    refine ⟨by simpa [offers] using a.1,?_,?_⟩
    · intro s h
      obtain ⟨z,p,rfl⟩:=List.mem_map.mp h
      exact bound_all a.2 p x
    intro P i v
    obtain ⟨z,m,l⟩:=opposite i a.2 x v
    exact ⟨_,List.mem_map.mpr ⟨z,m,rfl⟩,l⟩
  | bit l r il ir =>
    simp only [checkTree,Bool.and_eq_true] at a
    rw [offers]
    split
    · rename_i v
      rw [←at_child f (by decide : 0<2) v]
      exact il a.1 _
    rw [←at_child f (by decide : 0<2) (show x%2=1 by omega)]
    exact ir a.2 _
  | trit l m r il im ir =>
    simp only [checkTree,Bool.and_eq_true] at a
    rw [offers]
    split
    · rename_i v
      rw [←at_child f (by decide : 0<3) v]
      exact il a.1.1 _
    split
    · rename_i v
      rw [←at_child f (by decide : 0<3) v]
      exact im a.1.2 _
    rw [←at_child f (by decide : 0<3) (show x%3=2 by omega)]
    exact ir a.2 _

def root : Index := ⟨0,1,0⟩

theorem root_data (a : checkTree U V M tree root=true) (t : ℕ) :
    Data U V M t (offers tree t) := by
  simpa [root,atX] using certify a t

def short : Tree :=
  (.trit
    (.trit
     (.trit
      (.leaf [⟨5,512,9⟩])
      (.leaf [⟨709,2048,11⟩,⟨1061,3072,10⟩])
      (.leaf [⟨693,1024,10⟩,⟨146,216,3⟩]))
     (.bit
      (.leaf [⟨6,32,5⟩,⟨5,32,5⟩])
      (.leaf [⟨709,1024,10⟩,⟨1061,1536,9⟩]))
     (.bit
      (.leaf [⟨181,512,9⟩,⟨38,108,2⟩])
      (.leaf [⟨10,12,2⟩,⟨53,64,6⟩,⟨30,36,2⟩])))
    (.bit
     (.bit
      (.bit
       (.leaf [])
       (.trit
        (.leaf [⟨18,96,5⟩,⟨2,12,2⟩,⟨5,32,5⟩])
        (.leaf [⟨134,256,8⟩,⟨2133,4096,12⟩,⟨1061,2048,11⟩])
        (.leaf [⟨82,96,5⟩,⟨10,12,2⟩,⟨53,64,6⟩,⟨30,36,2⟩])))
      (.trit
       (.leaf [⟨35,162,1⟩,⟨10,48,4⟩,⟨213,1024,10⟩,⟨90,432,4⟩])
       (.leaf [⟨89,162,1⟩,⟨70,128,7⟩,⟨277,512,9⟩])
       (.leaf [⟨1349,1536,9⟩,⟨3589,4096,12⟩])))
     (.bit
      (.bit
       (.leaf [⟨6,32,5⟩,⟨5,32,5⟩])
       (.leaf [⟨709,1024,10⟩,⟨1061,1536,9⟩]))
      (.leaf [⟨13,16,4⟩])))
    (.trit
     (.trit
      (.leaf [⟨5,54,1⟩,⟨2,24,3⟩,⟨21,256,8⟩])
      (.leaf [⟨23,54,1⟩,⟨10,24,3⟩,⟨213,512,9⟩,⟨90,216,3⟩])
      (.leaf [⟨2325,3072,10⟩,⟨1541,2048,11⟩]))
     (.leaf [⟨37,64,6⟩])
     (.leaf [⟨117,128,7⟩,⟨66,72,3⟩])))

theorem short_checked : checkTree 114 6 4 short root=true := by
  decide +kernel

theorem short_price (t : ℕ) : Data 114 6 4 t (offers short t) :=
  root_data short_checked t

def balanced : Tree :=
  (.bit
    (.bit
     (.bit
      (.bit
       (.bit
        (.bit
         (.bit
          (.leaf [⟨3,512,9⟩])
          (.bit
           (.leaf [⟨195,768,8⟩])
           (.bit
            (.leaf [])
            (.leaf [⟨126,144,4⟩,⟨573,648,3⟩,⟨226,256,8⟩,⟨213,256,8⟩,⟨407,486,1⟩,⟨858,1024,10⟩,⟨137,162,1⟩,⟨434,512,9⟩,⟨245,288,5⟩,⟨218,256,8⟩]))))
         (.bit
          (.bit
           (.bit
            (.leaf [⟨8,128,7⟩,⟨21,384,7⟩,⟨14,256,8⟩,⟨13,216,3⟩])
            (.leaf [⟨1155,2048,11⟩]))
           (.leaf [⟨117,192,6⟩,⟨78,128,7⟩,⟨101,162,1⟩,⟨305,486,1⟩]))
          (.bit
           (.bit
            (.leaf [⟨24,128,7⟩,⟨29,144,4⟩,⟨26,128,7⟩,⟨85,512,9⟩,⟨27,162,1⟩,⟨24,144,4⟩,⟨37,216,3⟩,⟨28,162,1⟩,⟨90,512,9⟩,⟨53,288,5⟩,⟨30,162,1⟩])
            (.leaf [⟨1411,2048,11⟩,⟨670,972,2⟩]))
           (.leaf [⟨899,1024,10⟩]))))
        (.bit
         (.bit
          (.leaf [])
          (.bit
           (.leaf [⟨34,108,2⟩])
           (.bit
            (.trit
             (.leaf [⟨558,4096,12⟩,⟨70,512,9⟩,⟨277,2048,11⟩])
             (.leaf [⟨270,576,6⟩,⟨917,1944,3⟩,⟨966,2048,11⟩,⟨469,1024,10⟩,⟨893,1944,3⟩,⟨1882,4096,12⟩,⟨449,972,2⟩,⟨946,2048,11⟩])
             (.leaf [⟨462,576,6⟩,⟨1565,1944,3⟩,⟨618,768,8⟩,⟨3285,4096,12⟩,⟨1386,1728,6⟩]))
            (.leaf [⟨174,192,6⟩]))))
         (.leaf [⟨195,256,8⟩])))
       (.trit
        (.leaf [⟨3,18,1⟩,⟨6,32,5⟩,⟨21,128,7⟩,⟨9,54,1⟩])
        (.bit
         (.bit
          (.bit
           (.leaf [⟨6,96,5⟩,⟨21,384,7⟩,⟨14,256,8⟩,⟨13,216,3⟩])
           (.bit
            (.leaf [⟨867,3072,10⟩,⟨365,1296,4⟩])
            (.bit
             (.leaf [⟨150,384,7⟩,⟨341,864,5⟩,⟨202,512,9⟩,⟨597,1536,9⟩,⟨398,1024,10⟩,⟨1013,2592,5⟩])
             (.leaf [⟨2053,2304,8⟩,⟨2309,2592,5⟩]))))
          (.leaf [⟨117,192,6⟩,⟨78,128,7⟩,⟨101,162,1⟩,⟨305,486,1⟩]))
         (.bit
          (.bit
           (.leaf [⟨18,96,5⟩,⟨29,144,4⟩,⟨26,128,7⟩,⟨21,128,7⟩,⟨37,216,3⟩,⟨50,288,5⟩,⟨22,128,7⟩,⟨53,288,5⟩,⟨30,162,1⟩])
           (.leaf [⟨197,288,5⟩,⟨111,162,1⟩]))
          (.leaf [⟨143,162,1⟩,⟨42,48,4⟩,⟨53,64,6⟩,⟨137,162,1⟩,⟨434,512,9⟩,⟨54,64,6⟩,⟨189,216,3⟩])))
        (.leaf [⟨15,18,1⟩,⟨10,12,2⟩,⟨53,64,6⟩])))
      (.trit
       (.leaf [⟨6,32,5⟩,⟨5,32,5⟩])
       (.trit
        (.leaf [⟨6,36,2⟩,⟨3,18,1⟩,⟨6,32,5⟩,⟨21,128,7⟩])
        (.bit
         (.bit
          (.bit
           (.leaf [])
           (.bit
            (.leaf [⟨274,972,2⟩])
            (.bit
             (.leaf [⟨450,1152,7⟩,⟨2418,6144,11⟩,⟨806,2048,11⟩,⟨341,864,5⟩,⟨3077,7776,5⟩,⟨810,2048,11⟩,⟨597,1536,9⟩,⟨398,1024,10⟩])
             (.leaf [⟨1299,1458,1⟩,⟨866,972,2⟩]))))
          (.leaf [⟨90,144,4⟩,⟨117,192,6⟩,⟨78,128,7⟩,⟨101,162,1⟩]))
         (.bit
          (.leaf [])
          (.leaf [⟨126,144,4⟩,⟨573,648,3⟩,⟨226,256,8⟩,⟨213,256,8⟩,⟨407,486,1⟩,⟨858,1024,10⟩,⟨137,162,1⟩,⟨434,512,9⟩,⟨245,288,5⟩,⟨218,256,8⟩])))
        (.leaf [⟨30,36,2⟩,⟨15,18,1⟩,⟨47,54,1⟩,⟨143,162,1⟩,⟨42,48,4⟩,⟨213,256,8⟩,⟨90,108,2⟩]))
       (.leaf [⟨10,12,2⟩,⟨53,64,6⟩,⟨30,36,2⟩])))
     (.trit
      (.leaf [⟨5,32,5⟩,⟨3,18,1⟩])
      (.trit
       (.leaf [⟨3,18,1⟩,⟨6,32,5⟩,⟨21,128,7⟩,⟨9,54,1⟩])
       (.bit
        (.bit
         (.bit
          (.leaf [⟨6,96,5⟩,⟨5,96,5⟩,⟨13,216,3⟩])
          (.bit
           (.leaf [⟨54,192,6⟩,⟨47,162,1⟩,⟨602,2048,11⟩,⟨53,192,6⟩,⟨365,1296,4⟩])
           (.bit
            (.leaf [⟨150,384,7⟩,⟨341,864,5⟩,⟨202,512,9⟩,⟨149,384,7⟩,⟨1013,2592,5⟩])
            (.leaf [⟨2053,2304,8⟩,⟨2309,2592,5⟩]))))
         (.leaf [⟨29,48,4⟩,⟨101,162,1⟩,⟨305,486,1⟩]))
        (.bit
         (.bit
          (.leaf [⟨18,96,5⟩,⟨29,144,4⟩,⟨26,128,7⟩,⟨21,128,7⟩,⟨16,96,5⟩,⟨22,128,7⟩,⟨53,288,5⟩,⟨30,162,1⟩])
          (.leaf [⟨197,288,5⟩,⟨111,162,1⟩]))
         (.leaf [⟨143,162,1⟩,⟨42,48,4⟩,⟨53,64,6⟩,⟨40,48,4⟩,⟨54,64,6⟩,⟨189,216,3⟩])))
       (.leaf [⟨15,18,1⟩,⟨10,12,2⟩,⟨53,64,6⟩]))
      (.leaf [⟨13,16,4⟩])))
    (.trit
     (.bit
      (.bit
       (.leaf [])
       (.bit
        (.leaf [⟨10,36,2⟩])
        (.bit
         (.leaf [⟨50,128,7⟩])
         (.trit
          (.leaf [⟨114,384,7⟩,⟨38,128,7⟩,⟨37,128,7⟩])
          (.trit
           (.leaf [⟨646,3072,10⟩,⟨434,2048,11⟩,⟨110,512,9⟩,⟨107,486,1⟩,⟨323,1458,1⟩,⟨56,256,8⟩,⟨213,1024,10⟩,⟨90,432,4⟩])
           (.leaf [⟨264,486,1⟩,⟨1114,2048,11⟩,⟨357,648,3⟩,⟨282,512,9⟩,⟨277,512,9⟩])
           (.leaf [⟨426,486,1⟩,⟨898,1024,10⟩,⟨573,648,3⟩,⟨226,256,8⟩,⟨213,256,8⟩,⟨407,486,1⟩,⟨858,1024,10⟩,⟨365,432,4⟩,⟨216,256,8⟩,⟨245,288,5⟩,⟨218,256,8⟩]))
          (.leaf [⟨370,384,7⟩,⟨629,648,3⟩,⟨186,192,6⟩,⟨245,256,8⟩,⟨138,144,4⟩])))))
      (.trit
       (.leaf [⟨23,108,2⟩,⟨10,48,4⟩,⟨5,32,5⟩,⟨3,18,1⟩])
       (.bit
        (.bit
         (.bit
          (.leaf [⟨22,324,2⟩])
          (.bit
           (.leaf [⟨582,2048,11⟩,⟨47,162,1⟩,⟨602,2048,11⟩,⟨53,192,6⟩,⟨578,2048,11⟩])
           (.leaf [⟨381,486,1⟩,⟨254,324,2⟩])))
         (.leaf []))
        (.bit
         (.bit
          (.leaf [⟨198,1024,10⟩,⟨29,144,4⟩,⟨26,128,7⟩,⟨21,128,7⟩,⟨16,96,5⟩,⟨22,128,7⟩,⟨13,72,3⟩])
          (.leaf []))
         (.leaf [⟨383,432,4⟩,⟨454,512,9⟩,⟨53,64,6⟩,⟨40,48,4⟩,⟨54,64,6⟩,⟨47,54,1⟩,⟨143,162,1⟩])))
       (.leaf [⟨95,108,2⟩,⟨42,48,4⟩,⟨13,16,4⟩])))
     (.trit
      (.leaf [⟨6,32,5⟩,⟨5,32,5⟩])
      (.bit
       (.bit
        (.leaf [])
        (.bit
         (.leaf [⟨34,108,2⟩])
         (.bit
          (.trit
           (.leaf [⟨78,576,6⟩,⟨70,512,9⟩,⟨277,2048,11⟩])
           (.leaf [⟨270,576,6⟩,⟨120,256,8⟩,⟨117,256,8⟩,⟨112,243,0⟩,⟨474,1024,10⟩])
           (.leaf [⟨462,576,6⟩,⟨1565,1944,3⟩,⟨618,768,8⟩,⟨405,512,9⟩,⟨1626,2048,11⟩]))
          (.leaf [⟨174,192,6⟩]))))
       (.bit
        (.bit
         (.leaf [])
         (.bit
          (.bit
           (.leaf [⟨66,384,7⟩,⟨29,162,1⟩,⟨46,256,8⟩,⟨53,288,5⟩,⟨30,162,1⟩,⟨54,288,5⟩,⟨125,648,3⟩,⟨198,1024,10⟩,⟨29,144,4⟩,⟨269,1296,4⟩,⟨106,512,9⟩,⟨85,512,9⟩,⟨27,162,1⟩,⟨24,144,4⟩])
           (.leaf [⟨327,486,1⟩,⟨218,324,2⟩]))
          (.leaf [⟨274,324,2⟩])))
        (.leaf [⟨42,48,4⟩,⟨53,64,6⟩,⟨30,36,2⟩,⟨15,18,1⟩,⟨47,54,1⟩])))
      (.leaf [⟨10,12,2⟩,⟨53,64,6⟩,⟨30,36,2⟩]))
     (.trit
      (.trit
       (.leaf [⟨6,64,6⟩,⟨5,64,6⟩])
       (.leaf [⟨10,24,3⟩,⟨53,128,7⟩,⟨30,72,3⟩])
       (.bit
        (.bit
         (.leaf [])
         (.bit
          (.trit
           (.leaf [⟨471,4096,12⟩])
           (.leaf [⟨1838,4096,12⟩,⟨230,512,9⟩,⟨917,2048,11⟩])
           (.bit
            (.leaf [⟨450,1152,7⟩,⟨2418,6144,11⟩,⟨806,2048,11⟩,⟨341,864,5⟩,⟨3077,7776,5⟩,⟨810,2048,11⟩,⟨597,1536,9⟩,⟨398,1024,10⟩])
            (.leaf [⟨1299,1458,1⟩,⟨866,972,2⟩])))
          (.leaf [⟨274,324,2⟩])))
        (.leaf [⟨42,48,4⟩,⟨53,64,6⟩,⟨30,36,2⟩,⟨54,64,6⟩,⟨47,54,1⟩])))
      (.trit
       (.leaf [⟨35,162,1⟩,⟨10,48,4⟩,⟨5,32,5⟩,⟨3,18,1⟩])
       (.trit
        (.leaf [⟨46,256,8⟩,⟨45,256,8⟩,⟨58,324,2⟩])
        (.leaf [⟨251,486,1⟩,⟨198,384,7⟩,⟨261,512,9⟩])
        (.leaf [⟨434,512,9⟩,⟨54,64,6⟩,⟨47,54,1⟩,⟨143,162,1⟩,⟨42,48,4⟩,⟨53,64,6⟩]))
       (.leaf [⟨143,162,1⟩,⟨42,48,4⟩,⟨13,16,4⟩]))
      (.bit
       (.bit
        (.leaf [])
        (.bit
         (.bit
          (.leaf [⟨30,162,1⟩,⟨15,81,0⟩,⟨18,96,5⟩,⟨29,144,4⟩,⟨26,128,7⟩,⟨21,128,7⟩,⟨16,96,5⟩,⟨22,128,7⟩])
          (.leaf [⟨111,162,1⟩,⟨74,108,2⟩]))
         (.leaf [⟨94,108,2⟩])))
       (.leaf [⟨125,128,7⟩,⟨106,108,2⟩])))))

theorem balanced_checked : checkTree 4 4 14 balanced root=true := by
  decide +kernel

theorem balanced_price (t : ℕ) : Data 4 4 14 t (offers balanced t) :=
  root_data balanced_checked t


/- Two distinct inputs are necessary. -/
theorem mirrored (h : Cross P t x) : Cross P x t := by
  rcases h with ⟨v,w⟩|⟨v,w⟩
  · exact .inr ⟨w,v⟩
  exact .inl ⟨w,v⟩

theorem forward_gap (h : ¬Req P t) : ¬Adj P t :=
  fun g => h g.mp

theorem reverse_gap (h : ¬Req (fun y => ¬P y) t) : ¬Adj P t :=
  fun g => h (fun m r => m (g.mpr r))

theorem gaps (h : Cross P t x) : ¬Adj P t ∧ ¬Adj P x ∧ t≠x := by
  have sep (a : ℕ) (b : ¬Req P a) (c : ¬Req (fun y => ¬P y) a) : False := by
    by_cases f : P (1+3*a)
    · exact c (fun m => (m f).elim)
    exact b (fun m => (f m).elim)
  rcases h with ⟨u,v⟩|⟨u,v⟩
  · exact ⟨forward_gap u,reverse_gap v,by rintro rfl;exact sep _ u v⟩
  exact ⟨reverse_gap u,forward_gap v,by rintro rfl;exact sep _ v u⟩

def First (P : ℕ → Prop) (t : ℕ) :=
  ¬Adj P t ∧ ∀ y, y< t → Adj P y

theorem later (i : Inv P) (z : First P t) (w : Data U V M t (offers tree t)) :
    ∃ y∈offers tree t, t< y ∧ y+1≤ U*(t+1) ∧ Cross P t y := by
  obtain ⟨y,h,c⟩:=w.2.2 P i z.1
  obtain ⟨_,u,v⟩:=gaps c
  exact ⟨y,h,lt_of_le_of_ne (Nat.le_of_not_lt (fun l => u (z.2 y l))) v,
    (w.2.1 y h).1,c⟩

theorem first_two (i : Inv P) (z : First P t) :
    (∃ x∈offers short t, t< x ∧ x+1≤114*(t+1) ∧ Cross P t x) ∧
    (∃ y∈offers balanced t, t< y ∧ y+1≤4*(t+1) ∧ Cross P t y) :=
  ⟨later i z (short_price t),later i z (balanced_price t)⟩

def Remaining (P : ℕ → Prop) :=
  ∀ t, (∀ y, y< t → Adj P y) →
    (∀ x∈offers short t, t< x → x+1≤114*(t+1) → ¬Cross P t x) ∨
    (∀ x∈offers balanced t, t< x → x+1≤4*(t+1) → ¬Cross P t x)

theorem finish (i : Inv P) (h : Remaining P) (x : ℕ) : Adj P x := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    by_contra no
    obtain ⟨⟨a,b,c,d,e⟩,⟨u,v,w,y,z⟩⟩:=first_two i (t:=x) ⟨no,ih⟩
    rcases h x ih with l|r
    · exact l a b c d e
    exact r u v w y z

theorem if_done (h : NoNontrivialCycle ∧ NoDivergentOrbit) (t : ℕ) : Adj Reach t := by
  have w:=collatz_of_open_steps h.1 h.2
  exact iff_of_true (w _ (by omega : 0<1+3*t)) (w _ (by omega : 0<2+3*t))

theorem remaining_steps :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining Reach := by
  constructor
  · intro h t _
    exact .inl (fun _ _ _ _ c => (gaps c).1 (if_done h t))
  intro h
  exact open_steps_of_collatz (Packet.adjacent_descent invariant ⟨0,rfl⟩ (finish invariant h))

/- A moving interval. Only one direction is required, independently at
each interval. -/
def Run (P : ℕ → Prop) (n : ℕ) :=
  ∀ t, n≤ t+1 → t+1≤96*n → Req P t

def Either (P : ℕ → Prop) (n : ℕ) :=
  Run P n ∨ Run (fun y => ¬P y) n

theorem no_cross (h : Either P n) (l : n≤ t+1) (r : t+1≤96*n)
    (u : n≤ x+1) (v : x+1≤96*n) : ¬Cross P t x := by
  intro c
  rcases c with ⟨a,b⟩|⟨a,b⟩
  · exact h.elim (fun f => a (f t l r)) (fun g => b (g x u v))
  exact h.elim (fun f => b (f x u v)) (fun g => a (g t l r))

theorem band (i : Inv P) (h : Either P n) : Packet.Band P (4*n) := by
  intro t l r
  by_contra no
  obtain ⟨x,u,c⟩:=(balanced_price t).2.2 _ i no
  obtain ⟨v,w⟩:=(balanced_price t).2.1 x u
  exact no_cross h (by omega : n≤ t+1) (by omega) (by omega : n≤ x+1) (by omega) c

theorem both_on_each_scale (i : Inv P) (u : x%3≠0) (g : ¬(P x ↔ P 1))
    (a : 0< n) (l : x≤24*n) :
    ∃ t y, 4*n≤ t+1 ∧ t+1≤24*n ∧ y∈offers balanced t ∧ n≤ y+1 ∧ y+1≤96*n ∧
      Cross P t y := by
  obtain ⟨t,f,v,e⟩:=Packet.miss i u g (n:=4*n) (by omega) (by omega)
  obtain ⟨y,h,c⟩:=(balanced_price t).2.2 _ i e
  obtain ⟨r,s⟩:=(balanced_price t).2.1 y h
  exact ⟨t,y,f,by omega,h,by omega,by omega,c⟩

theorem scale_steps :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ ∀ N, ∃ n, N≤ n ∧ Either Reach n := by
  constructor
  · intro h N
    exact ⟨N,le_rfl,.inl (fun t _ _ => (if_done h t).mp)⟩
  intro h
  have units (x : ℕ) (u : x%3≠0) : Reach x ↔ Reach 1 := by
    obtain ⟨n,l,q⟩:=h x
    exact Packet.constant_below (n:=4*n) (by omega) invariant (band invariant q) u (by omega)
  apply open_steps_of_collatz
  apply Packet.adjacent_descent invariant ⟨0,rfl⟩
  intro t
  exact (units _ (by omega : (1+3*t)%3≠0)).trans (units _ (by omega : (2+3*t)%3≠0)).symm


#print axioms same
#print axioms equivalent
#print axioms bounds
#print axioms bound_all
#print axioms travel
#print axioms opposite
#print axioms at_child
#print axioms certify
#print axioms root_data
#print axioms short_checked
#print axioms short_price
#print axioms balanced_checked
#print axioms balanced_price
#print axioms mirrored
#print axioms forward_gap
#print axioms reverse_gap
#print axioms gaps
#print axioms later
#print axioms first_two
#print axioms finish
#print axioms if_done
#print axioms remaining_steps
#print axioms no_cross
#print axioms band
#print axioms both_on_each_scale
#print axioms scale_steps
end CollatzConjecture.SignedPower.UnitDirections
