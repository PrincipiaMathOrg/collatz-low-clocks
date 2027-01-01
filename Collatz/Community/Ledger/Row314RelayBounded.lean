import Collatz.Community.Ledger.Row314RelayTrit

/-!
A finite comparison calculus retaining uniform bounds on the number
of buyers and their sizes.  The two inverse rules require every branch.
-/
namespace CollatzConjecture.Row314RelayBounded
open Row314CriticalTransfer (Inv Valid)
open Row314RelayAway (Single)
open Row314RelayTrit (Cell atN move bit trit)
open ThreeLowPairRank (Q)

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

abbrev Formula := ℕ → (ℕ → Prop) → Prop

def Pack (S : ℕ → Prop) (t k : ℕ) (xs : List ℕ) : Prop :=
  xs.length ≤ k ∧ ∀ d ∈ xs, S d ∧ t+1 ≤ k*d ∧ d ≤ k*(t+1)
def Holds (xs : List ℕ) (P : ℕ → Prop) := ∀ d∈xs, Q P d
def Serves (S : ℕ → Prop) (R : Formula) : Prop :=
  ∃ k : ℕ, ∀ t, ∃ xs, Pack S t k xs ∧ ∀ P : ℕ → Prop, Inv P → Holds xs P → R t P

variable {S P : ℕ → Prop} {x y z : Cell} {R R' W : Formula}
  {t u k n m h : ℕ} {xs ys : List ℕ}

theorem Pack.up (a : Pack S t k xs) (l : k≤n) : Pack S t n xs := by
  refine ⟨a.1.trans l,fun d e => ?_⟩
  obtain ⟨s,b,c⟩:=a.2 _ e
  exact ⟨s,b.trans (Nat.mul_le_mul_right _ l),c.trans (Nat.mul_le_mul_right _ l)⟩

theorem Pack.both (a : Pack S t k xs) (b : Pack S t n ys) :
    Pack S t (k+n) (xs++ys) := by
  constructor
  · rw [List.length_append]
    exact Nat.add_le_add a.1 b.1
  intro d w
  rcases List.mem_append.mp w with e|e
  · exact (a.up (Nat.le_add_right _ _)).2 d e
  exact (b.up (Nat.le_add_left _ _)).2 d e

theorem Pack.reindex (a : Pack S t k xs) (p : 0<h)
    (l : u+1≤h*(t+1)) (r : t+1≤h*(u+1)) : Pack S u (h*k) xs := by
  refine ⟨a.1.trans (Nat.le_mul_of_pos_left _ p),fun d e => ?_⟩
  obtain ⟨s,b,c⟩:=a.2 _ e
  refine ⟨s,?_,?_⟩
  · rw [Nat.mul_assoc]
    exact l.trans (Nat.mul_le_mul_left _ b)
  rw [Nat.mul_comm h k,Nat.mul_assoc]
  exact c.trans (Nat.mul_le_mul_left _ r)

theorem Serves.map (a : Serves S R)
    (f : ∀ t (P : ℕ → Prop), Inv P → R t P → W t P) : Serves S W := by
  obtain ⟨k,a⟩:=a
  refine ⟨k,fun t => ?_⟩
  obtain ⟨xs,m,g⟩:=a t
  exact ⟨xs,m,fun P i e => f t P i (g P i e)⟩

theorem Serves.pair (a : Serves S R) (b : Serves S R') :
    Serves S (fun t P => R t P ∧ R' t P) := by
  obtain ⟨k,a⟩:=a
  obtain ⟨n,b⟩:=b
  refine ⟨k+n,fun t => ?_⟩
  obtain ⟨xs,m,g⟩:=a t
  obtain ⟨ys,r,w⟩:=b t
  exact ⟨_,m.both r,fun P i f =>
    ⟨g P i (fun d e => f d (List.mem_append.mpr (.inl e))),
     w P i (fun d e => f d (List.mem_append.mpr (.inr e)))⟩⟩

theorem Serves.pull (a : Serves S R) (f : ℕ → ℕ) (p : 0<h)
    (l : ∀ t, t+1≤h*(f t+1)) (r : ∀ t, f t+1≤h*(t+1)) :
    Serves S (fun t P => R (f t) P) := by
  obtain ⟨k,a⟩:=a
  refine ⟨h*k,fun t => ?_⟩
  obtain ⟨xs,m,g⟩:=a (f t)
  exact ⟨_,m.reindex p (l t) (r t),g⟩

abbrev D (S : ℕ → Prop) (x y : Cell) :=
  Serves S (fun t P => P (atN x t) ↔ P (atN y t))

theorem rev (r : D S x y) : D S y x :=
  Serves.map r (fun _ _ _ p => p.symm)
theorem cat (a : D S x y) (b : D S y z) : D S x z :=
  (Serves.pair a b).map (fun _ _ _ p => p.1.trans p.2)

theorem step (j : ℕ) (small : j≤4) (r : D S x y) : D S (move x j) (move y j) := by
  by_cases p : j<2
  · have a:=Serves.pull r (fun t => 2*t+j) (show 0<2 by decide)
      (by intro t;omega) (by intro t;omega)
    apply a.map
    intro t P i g
    rw [bit x j t p,bit y j t p]
    exact (i _).symm.trans (g.trans (i _))
  have a:=Serves.pull r (fun t => 3*t+(j-2)) (show 0<3 by decide)
    (by intro t; omega) (by intro t; omega)
  apply a.map
  intro t P i g
  rw [trit x j t (by omega),trit y j t (by omega)]
  exact g

theorem two (a : D S (move x 0) (move y 0))
    (b : D S (move x 1) (move y 1)) : D S x y := by
  have r:=(Serves.pair a b).pull (fun t => t/2) (show 0<2 by decide)
    (by intro t;omega) (by intro t;omega)
  apply r.map
  intro t P i g
  have part (j : ℕ) (p : j<2) (e : 2*(t/2)+j=t)
      (h : P (atN (move x j) (t/2)) ↔ P (atN (move y j) (t/2))) :
      P (atN x t) ↔ P (atN y t) := by
    rw [bit _ _ _ p,bit _ _ _ p,e] at h
    exact (i _).trans (h.trans (i _).symm)
  by_cases f : t%2=0
  · exact part 0 (by decide) (by omega) g.1
  exact part 1 (by decide) (by omega) g.2

theorem three (a : D S (move x 2) (move y 2))
    (b : D S (move x 3) (move y 3)) (c : D S (move x 4) (move y 4)) : D S x y := by
  have r:=(Serves.pair a (Serves.pair b c)).pull (fun t => t/3) (show 0<3 by decide)
    (by intro t;omega) (by intro t;omega)
  apply r.map
  intro t P i g
  have part (j : ℕ) (p : 2≤j) (e : 3*(t/3)+(j-2)=t)
      (h : P (atN (move x j) (t/3)) ↔ P (atN (move y j) (t/3))) :
      P (atN x t) ↔ P (atN y t) := by
    rw [trit _ _ _ p,trit _ _ _ p,e] at h
    exact h
  rcases (show t%3=0 ∨ t%3=1 ∨ t%3=2 by omega) with h|h|h
  · exact part 2 (by decide) (by omega) g.1
  · exact part 3 (by decide) (by omega) g.2.1
  exact part 4 (by decide) (by omega) g.2.2

theorem first : D Single ⟨1,9⟩ ⟨8,81⟩ := by
  refine ⟨18874368,fun t => ?_⟩
  obtain ⟨xs,e,b,a⟩:=WalletSinglePaths.cover (1+9*t) (by omega)
  refine ⟨xs,⟨by omega,fun d m => ?_⟩,?_⟩
  · obtain ⟨s,l,h⟩:=b d m
    exact ⟨s,by omega,by norm_num at h;omega⟩
  intro P i pay
  have r : Q P (1+9*t) := a P i pay
  unfold Q at r
  rw [show 9*(1+9*t)-1=8+81*t by omega] at r
  exact r

theorem comparison (start : D S ⟨1,9⟩ ⟨8,81⟩) : D S ⟨1,3⟩ ⟨2,3⟩ := by
  have p0 : D S ⟨1,9⟩ ⟨8,81⟩ := start
  have p1 : D S ⟨2,27⟩ ⟨4,81⟩ := step 0 (by decide) p0
  have p2 : D S ⟨5,9⟩ ⟨134,243⟩ := step 1 (by decide) p0
  have p3 : D S ⟨1,27⟩ ⟨2,81⟩ := step 0 (by decide) p1
  have p4 : D S ⟨44,81⟩ ⟨128,243⟩ := step 1 (by decide) p1
  have p5 : D S ⟨8,27⟩ ⟨67,243⟩ := step 0 (by decide) p2
  have p6 : D S ⟨7,9⟩ ⟨566,729⟩ := step 1 (by decide) p2
  have p7 : D S ⟨2,81⟩ ⟨1,81⟩ := step 0 (by decide) p3
  have p8 : D S ⟨14,27⟩ ⟨125,243⟩ := step 1 (by decide) p3
  have p9 : D S ⟨55,81⟩ ⟨164,243⟩ := step 4 (by decide) p3
  have p10 : D S ⟨22,81⟩ ⟨64,243⟩ := step 0 (by decide) p4
  have p11 : D S ⟨188,243⟩ ⟨557,729⟩ := step 1 (by decide) p4
  have p12 : D S ⟨4,27⟩ ⟨101,729⟩ := step 0 (by decide) p5
  have p13 : D S ⟨53,81⟩ ⟨155,243⟩ := step 1 (by decide) p5
  have p14 : D S ⟨11,27⟩ ⟨283,729⟩ := step 0 (by decide) p6
  have p15 : D S ⟨14,27⟩ ⟨41,81⟩ := step 1 (by decide) (cat p3 p7)
  have p16 : D S ⟨62,81⟩ ⟨184,243⟩ := step 1 (by decide) p8
  have p17 : D S ⟨68,81⟩ ⟨611,729⟩ := step 4 (by decide) p8
  have p18 : D S ⟨155,243⟩ ⟨461,729⟩ := step 1 (by decide) p10
  have p19 : D S ⟨647,729⟩ ⟨643,729⟩ := step 1 (by decide) p11
  have p20 : D S ⟨47,81⟩ ⟨415,729⟩ := step 1 (by decide) p12
  have p21 : D S ⟨80,243⟩ ⟨233,729⟩ := step 0 (by decide) p13
  have p22 : D S ⟨19,27⟩ ⟨506,729⟩ := step 1 (by decide) p14
  have p23 : D S ⟨7,27⟩ ⟨62,243⟩ := step 0 (by decide) p15
  have p24 : D S ⟨62,81⟩ ⟨61,81⟩ := step 1 (by decide) p15
  have p25 : D S ⟨31,81⟩ ⟨92,243⟩ := step 0 (by decide) p16
  have p26 : D S ⟨688,729⟩ ⟨686,729⟩ := step 1 (by decide) p19
  have p27 : D S ⟨64,81⟩ ⟨572,729⟩ := step 1 (by decide) p20
  have p28 : D S ⟨11,81⟩ ⟨31,243⟩ := step 0 (by decide) p23
  have p29 : D S ⟨17,27⟩ ⟨458,729⟩ := step 1 (by decide) p23
  have p30 : D S ⟨215,243⟩ ⟨71,81⟩ := step 1 (by decide) p24
  have p31 : D S ⟨143,243⟩ ⟨142,243⟩ := step 3 (by decide) p24
  have p32 : D S ⟨47,243⟩ ⟨46,243⟩ := step 0 (by decide) p25
  have p33 : D S ⟨344,729⟩ ⟨343,729⟩ := step 0 (by decide) p26
  have p34 : D S ⟨32,81⟩ ⟨286,729⟩ := step 0 (by decide) p27
  have p35 : D S ⟨46,81⟩ ⟨137,243⟩ := step 1 (by decide) p28
  have p36 : D S ⟨26,81⟩ ⟨229,729⟩ := step 0 (by decide) p29
  have p37 : D S ⟨229,243⟩ ⟨76,81⟩ := step 1 (by decide) p30
  have p38 : D S ⟨458,729⟩ ⟨152,243⟩ := step 3 (by decide) p30
  have p39 : D S ⟨143,729⟩ ⟨142,729⟩ := step 2 (by decide) p31
  have p40 : D S ⟨71,729⟩ ⟨23,243⟩ := step 0 (by decide) p32
  have p41 : D S ⟨145,243⟩ ⟨434,729⟩ := step 1 (by decide) p32
  have p42 : D S ⟨16,81⟩ ⟨143,729⟩ := step 0 (by decide) p34
  have p43 : D S ⟨46,243⟩ ⟨137,729⟩ := step 2 (by decide) p35
  have p44 : D S ⟨344,729⟩ ⟨38,81⟩ := step 0 (by decide) p37
  have p45 : D S ⟨229,729⟩ ⟨76,243⟩ := step 2 (by decide) p37
  have p46 : D S ⟨44,81⟩ ⟨395,729⟩ := step 3 (by decide) (cat p29 p38)
  have p47 : D S ⟨400,729⟩ ⟨133,243⟩ := step 1 (by decide) p40
  have p48 : D S ⟨71,729⟩ ⟨8,81⟩ := step 0 (by decide) (cat (rev p39) (rev p42))
  have p49 : D S ⟨436,729⟩ ⟨146,243⟩ := step 1 (by decide) (rev p42)
  have p50 : D S ⟨13,81⟩ ⟨38,243⟩ := step 0 (by decide) (cat p36 p45)
  have p51 : D S ⟨2,27⟩ ⟨35,729⟩ := step 0 (by decide) (cat (cat p0 (rev p48)) p40)
  have p52 : D S ⟨5,9⟩ ⟨400,729⟩ := step 1 (by decide) (cat p0 (rev p48))
  have p53 : D S ⟨218,729⟩ ⟨73,243⟩ := step 0 (by decide) p49
  have p54 : D S ⟨20,243⟩ ⟨19,243⟩ := step 0 (by decide) p50
  have p55 : D S ⟨47,81⟩ ⟨422,729⟩ := step 1 (by decide) p50
  have p56 : D S ⟨44,81⟩ ⟨382,729⟩ := step 1 (by decide) p51
  have p57 : D S ⟨7,9⟩ ⟨188,243⟩ := step 1 (by decide) (cat p52 p47)
  have p58 : D S ⟨395,729⟩ ⟨131,243⟩ := step 1 (by decide) p54
  have p59 : D S ⟨263,729⟩ ⟨262,729⟩ := step 3 (by decide) p54
  have p60 : D S ⟨506,729⟩ ⟨505,729⟩ := step 4 (by decide) p54
  have p61 : D S ⟨22,81⟩ ⟨191,729⟩ := step 0 (by decide) p56
  have p62 : D S ⟨94,243⟩ ⟨11,27⟩ := step 0 (by decide) (rev p57)
  have p63 : D S ⟨647,729⟩ ⟨8,9⟩ := step 1 (by decide) (rev p57)
  have p64 : D S ⟨188,243⟩ ⟨187,243⟩ := step 1 (by decide) (cat p46 p58)
  have p65 : D S ⟨44,243⟩ ⟨131,729⟩ := step 2 (by decide) (cat p46 p58)
  have p66 : D S ⟨206,243⟩ ⟨617,729⟩ := step 4 (by decide) (cat p46 p58)
  have p67 : D S ⟨23,27⟩ ⟨617,729⟩ := step 1 (by decide) (cat p22 p60)
  have p68 : D S ⟨155,243⟩ ⟨460,729⟩ := step 1 (by decide) p61
  have p69 : D S ⟨47,243⟩ ⟨17,81⟩ := step 0 (by decide) p62
  have p70 : D S ⟨686,729⟩ ⟨26,27⟩ := step 1 (by decide) (cat (rev p19) p63)
  have p71 : D S ⟨8,9⟩ ⟨215,243⟩ := step 1 (by decide) (cat p57 p64)
  have p72 : D S ⟨103,243⟩ ⟨35,81⟩ := step 0 (by decide) (cat p66 (rev p67))
  have p73 : D S ⟨80,243⟩ ⟨230,729⟩ := step 0 (by decide) (cat p13 p68)
  have p74 : D S ⟨23,243⟩ ⟨26,243⟩ := step 0 (by decide) (cat (rev p32) p69)
  have p75 : D S ⟨434,729⟩ ⟨49,81⟩ := step 1 (by decide) (cat (rev p32) p69)
  have p76 : D S ⟨343,729⟩ ⟨13,27⟩ := step 0 (by decide) p70
  have p77 : D S ⟨107,243⟩ ⟨4,9⟩ := step 0 (by decide) (cat (rev p30) (rev p71))
  have p78 : D S ⟨76,81⟩ ⟨26,27⟩ := step 1 (by decide) (cat (rev p30) (rev p71))
  have p79 : D S ⟨71,243⟩ ⟨8,27⟩ := step 2 (by decide) (cat (rev p30) (rev p71))
  have p80 : D S ⟨233,243⟩ ⟨26,27⟩ := step 4 (by decide) (cat (rev p30) (rev p71))
  have p81 : D S ⟨173,243⟩ ⟨58,81⟩ := step 1 (by decide) p72
  have p82 : D S ⟨40,243⟩ ⟨115,729⟩ := step 0 (by decide) p73
  have p83 : D S ⟨218,729⟩ ⟨74,243⟩ := step 0 (by decide) (cat p41 p75)
  have p84 : D S ⟨19,81⟩ ⟨20,81⟩ := step 0 (by decide) (cat (cat (rev p44) p33) p76)
  have p85 : D S ⟨179,243⟩ ⟨20,27⟩ := step 1 (by decide) (cat (cat (rev p44) p33) p76)
  have p86 : D S ⟨175,243⟩ ⟨20,27⟩ := step 1 (by decide) p77
  have p87 : D S ⟨80,81⟩ ⟨236,243⟩ := step 1 (by decide) (rev p78)
  have p88 : D S ⟨35,81⟩ ⟨314,729⟩ := step 3 (by decide) (rev p79)
  have p89 : D S ⟨62,81⟩ ⟨557,729⟩ := step 4 (by decide) (rev p79)
  have p90 : D S ⟨26,81⟩ ⟨233,729⟩ := step 2 (by decide) (rev p80)
  have p91 : D S ⟨53,81⟩ ⟨476,729⟩ := step 3 (by decide) (rev p80)
  have p92 : D S ⟨80,81⟩ ⟨719,729⟩ := step 4 (by decide) (rev p80)
  have p93 : D S ⟨208,243⟩ ⟨209,243⟩ := step 1 (by decide) p81
  have p94 : D S ⟨425,729⟩ ⟨422,729⟩ := step 1 (by decide) p82
  have p95 : D S ⟨158,243⟩ ⟨476,729⟩ := step 1 (by decide) (cat (rev p53) p83)
  have p96 : D S ⟨316,729⟩ ⟨317,729⟩ := step 3 (by decide) (cat (rev p53) p83)
  have p97 : D S ⟨29,243⟩ ⟨10,81⟩ := step 0 (by decide) p84
  have p98 : D S ⟨50,81⟩ ⟨152,243⟩ := step 1 (by decide) p84
  have p99 : D S ⟨211,243⟩ ⟨71,81⟩ := step 1 (by decide) p85
  have p100 : D S ⟨10,27⟩ ⟨263,729⟩ := step 0 (by decide) (rev p86)
  have p101 : D S ⟨71,81⟩ ⟨209,243⟩ := step 1 (by decide) (rev p86)
  have p102 : D S ⟨719,729⟩ ⟨242,243⟩ := step 1 (by decide) (rev p87)
  have p103 : D S ⟨92,243⟩ ⟨11,27⟩ := step 0 (by decide) (cat (cat (cat (rev p24) p89) (rev p11)) (rev p57))
  have p104 : D S ⟨104,243⟩ ⟨314,729⟩ := step 0 (by decide) p93
  have p105 : D S ⟨64,81⟩ ⟨577,729⟩ := step 1 (by decide) (cat p55 (rev p94))
  have p106 : D S ⟨80,243⟩ ⟨79,243⟩ := step 0 (by decide) (cat p91 (rev p95))
  have p107 : D S ⟨53,243⟩ ⟨158,729⟩ := step 2 (by decide) (cat p91 (rev p95))
  have p108 : D S ⟨26,81⟩ ⟨25,81⟩ := step 0 (by decide) (cat (cat p29 p38) (rev p98))
  have p109 : D S ⟨4,9⟩ ⟨317,729⟩ := step 0 (by decide) (cat (cat p71 p30) (rev p99))
  have p110 : D S ⟨26,27⟩ ⟨227,243⟩ := step 1 (by decide) (cat (cat p71 p30) (rev p99))
  have p111 : D S ⟨5,27⟩ ⟨131,729⟩ := step 0 (by decide) (cat p100 p59)
  have p112 : D S ⟨4,9⟩ ⟨314,729⟩ := step 0 (by decide) (cat (cat p71 p30) p101)
  have p113 : D S ⟨40,81⟩ ⟨121,243⟩ := step 0 (by decide) (cat p92 p102)
  have p114 : D S ⟨56,81⟩ ⟨19,27⟩ := step 1 (by decide) (cat p25 p103)
  have p115 : D S ⟨53,243⟩ ⟨52,243⟩ := step 0 (by decide) (cat p88 (rev p104))
  have p116 : D S ⟨161,243⟩ ⟨53,81⟩ := step 1 (by decide) p108
  have p117 : D S ⟨26,243⟩ ⟨25,243⟩ := step 2 (by decide) p108
  have p118 : D S ⟨107,243⟩ ⟨106,243⟩ := step 3 (by decide) p108
  have p119 : D S ⟨2,9⟩ ⟨158,729⟩ := step 0 (by decide) (cat p109 (rev p96))
  have p120 : D S ⟨80,81⟩ ⟨235,243⟩ := step 1 (by decide) p110
  have p121 : D S ⟨22,243⟩ ⟨8,81⟩ := step 0 (by decide) (cat p65 (rev p111))
  have p122 : D S ⟨58,81⟩ ⟨20,27⟩ := step 1 (by decide) (cat p88 (rev p112))
  have p123 : D S ⟨20,81⟩ ⟨182,729⟩ := step 0 (by decide) p113
  have p124 : D S ⟨28,81⟩ ⟨29,81⟩ := step 0 (by decide) p114
  have p125 : D S ⟨218,243⟩ ⟨73,81⟩ := step 4 (by decide) p114
  have p126 : D S ⟨67,81⟩ ⟨202,243⟩ := step 1 (by decide) (rev p116)
  have p127 : D S ⟨242,243⟩ ⟨239,243⟩ := step 1 (by decide) p120
  have p128 : D S ⟨2,27⟩ ⟨11,243⟩ := step 0 (by decide) (cat p0 (rev p121))
  have p129 : D S ⟨10,27⟩ ⟨29,81⟩ := step 0 (by decide) (rev p122)
  have p130 : D S ⟨29,243⟩ ⟨91,729⟩ := step 0 (by decide) (cat p84 p123)
  have p131 : D S ⟨14,81⟩ ⟨44,243⟩ := step 0 (by decide) p124
  have p132 : D S ⟨461,729⟩ ⟨154,243⟩ := step 3 (by decide) p125
  have p133 : D S ⟨74,81⟩ ⟨668,729⟩ := step 1 (by decide) p126
  have p134 : D S ⟨242,243⟩ ⟨241,243⟩ := step 1 (by decide) (cat (cat p92 p102) p127)
  have p135 : D S ⟨44,81⟩ ⟨127,243⟩ := step 1 (by decide) p128
  have p136 : D S ⟨164,243⟩ ⟨56,81⟩ := step 1 (by decide) (cat p124 (rev p129))
  have p137 : D S ⟨8,81⟩ ⟨7,81⟩ := step 0 (by decide) (cat (cat p111 (rev p65)) (rev p131))
  have p138 : D S ⟨80,243⟩ ⟨77,243⟩ := step 0 (by decide) (cat (cat p13 p18) p132)
  have p139 : D S ⟨37,81⟩ ⟨334,729⟩ := step 0 (by decide) p133
  have p140 : D S ⟨188,243⟩ ⟨185,243⟩ := step 1 (by decide) p135
  have p141 : D S ⟨23,27⟩ ⟨611,729⟩ := step 1 (by decide) (cat (rev p114) (rev p136))
  have p142 : D S ⟨5,9⟩ ⟨44,81⟩ := step 1 (by decide) (cat p0 p137)
  have p143 : D S ⟨53,81⟩ ⟨160,243⟩ := step 1 (by decide) (cat (cat (cat (rev p108) p90) (rev p21)) p138)
  have p144 : D S ⟨71,81⟩ ⟨214,243⟩ := step 1 (by decide) (cat (cat (cat (rev p24) p89) (rev p11)) p140)
  have p145 : D S ⟨35,81⟩ ⟨34,81⟩ := step 0 (by decide) (cat p141 (rev p17))
  have p146 : D S ⟨22,81⟩ ⟨8,27⟩ := step 0 (by decide) (rev p142)
  have p147 : D S ⟨2,9⟩ ⟨17,81⟩ := step 0 (by decide) (cat (cat p112 (rev p88)) p145)
  have p148 : D S ⟨4,27⟩ ⟨11,81⟩ := step 0 (by decide) (rev p146)
  have p149 : D S ⟨49,81⟩ ⟨17,27⟩ := step 1 (by decide) (rev p147)
  have p150 : D S ⟨47,81⟩ ⟨46,81⟩ := step 1 (by decide) p148
  have p151 : D S ⟨22,27⟩ ⟨65,81⟩ := step 1 (by decide) (rev p149)
  have p152 : D S ⟨71,243⟩ ⟨23,81⟩ := step 0 (by decide) p150
  have p153 : D S ⟨74,81⟩ ⟨73,81⟩ := step 1 (by decide) p151
  have p154 : D S ⟨53,81⟩ ⟨52,81⟩ := step 1 (by decide) (cat (rev p79) p152)
  have p155 : D S ⟨233,243⟩ ⟨77,81⟩ := step 1 (by decide) p153
  have p156 : D S ⟨80,81⟩ ⟨79,81⟩ := step 1 (by decide) (cat (rev p80) p155)
  have p157 : D S ⟨1,9⟩ ⟨1,27⟩ := three (x:=⟨1,9⟩) (y:=⟨1,27⟩) (cat p3 p7) (cat p129 (rev p124)) (cat (cat (rev p114) (rev p136)) (rev p9))
  have p158 : D S ⟨1,9⟩ ⟨2,27⟩ := three (x:=⟨1,9⟩) (y:=⟨2,27⟩) p3 p129 (rev p114)
  have p159 : D S ⟨1,3⟩ ⟨7,27⟩ := three (x:=⟨1,3⟩) (y:=⟨7,27⟩) (cat p0 p137) (cat (cat p112 (rev p88)) p145) (cat (cat (cat p57 p11) (rev p89)) p24)
  have p160 : D S ⟨1,3⟩ ⟨8,27⟩ := three (x:=⟨1,3⟩) (y:=⟨8,27⟩) p0 (cat p112 (rev p88)) (cat (cat p57 p11) (rev p89))
  have p161 : D S ⟨4,9⟩ ⟨11,27⟩ := three (x:=⟨4,9⟩) (y:=⟨11,27⟩) p148 (cat (cat (rev p76) (rev p33)) p44) p151
  have p162 : D S ⟨5,9⟩ ⟨14,27⟩ := three (x:=⟨5,9⟩) (y:=⟨14,27⟩) (cat (cat p111 (rev p65)) (rev p131)) p15 (cat p141 (rev p17))
  have p163 : D S ⟨2,3⟩ ⟨17,27⟩ := three (x:=⟨2,3⟩) (y:=⟨17,27⟩) p147 p142 (cat p71 p30)
  have p164 : D S ⟨19,27⟩ ⟨20,27⟩ := three (x:=⟨19,27⟩) (y:=⟨20,27⟩) p84 (rev p150) (rev p153)
  have p165 : D S ⟨8,9⟩ ⟨23,27⟩ := three (x:=⟨8,9⟩) (y:=⟨23,27⟩) (cat (rev p79) p152) (cat (cat p29 p38) (rev p98)) (cat (rev p80) p155)
  have p166 : D S ⟨25,27⟩ ⟨26,27⟩ := three (x:=⟨25,27⟩) (y:=⟨26,27⟩) (rev p108) (rev p154) (rev p156)
  have p167 : D S ⟨1,3⟩ ⟨25,81⟩ := three (x:=⟨1,3⟩) (y:=⟨25,81⟩) (cat (cat (cat (cat p0 (rev p48)) p40) p74) p117) (cat (rev p77) p118) (cat p57 p64)
  have p168 : D S ⟨2,3⟩ ⟨52,81⟩ := three (x:=⟨2,3⟩) (y:=⟨52,81⟩) (cat (cat p119 (rev p107)) p115) (cat p52 p47) (cat (cat p71 p30) p144)
  have p169 : D S ⟨25,27⟩ ⟨79,81⟩ := three (x:=⟨25,27⟩) (y:=⟨79,81⟩) (cat (cat (cat (rev p108) p90) (rev p21)) p106) (cat (rev p154) p143) (cat (cat (cat (rev p156) p92) p102) p134)
  have p170 : D S ⟨10,27⟩ ⟨91,243⟩ := three (x:=⟨10,27⟩) (y:=⟨91,243⟩) (cat (rev p97) p130) p139 p105
  have p171 : D S ⟨5,27⟩ ⟨137,729⟩ := step 0 (by decide) p170
  have p172 : D S ⟨17,27⟩ ⟨16,27⟩ := step 1 (by decide) (cat (cat (cat (cat p147 (rev p69)) p32) p43) (rev p171))
  have p173 : D S ⟨4,9⟩ ⟨10,27⟩ := two (x:=⟨4,9⟩) (y:=⟨10,27⟩) (cat (cat (cat (cat p147 (rev p69)) p32) p43) (rev p171)) (cat (rev p164) (rev p114))
  have p174 : D S ⟨1,9⟩ ⟨2,9⟩ := three (x:=⟨1,9⟩) (y:=⟨2,9⟩) (cat (rev p157) p158) (cat (rev p173) p161) p164
  have p175 : D S ⟨2,3⟩ ⟨5,9⟩ := three (x:=⟨2,3⟩) (y:=⟨5,9⟩) (cat (cat (cat (cat p147 (rev p69)) p32) p43) (rev p171)) p162 p165
  have p176 : D S ⟨7,9⟩ ⟨8,9⟩ := three (x:=⟨7,9⟩) (y:=⟨8,9⟩) (cat (rev p159) p160) (rev p172) p166
  have p177 : D S ⟨7,9⟩ ⟨25,27⟩ := three (x:=⟨7,9⟩) (y:=⟨25,27⟩) (cat (rev p159) p167) (cat (cat (rev p172) (rev p163)) p168) p169
  have p178 : D S ⟨1,3⟩ ⟨1,9⟩ := two (x:=⟨1,3⟩) (y:=⟨1,9⟩) (cat (rev p174) p158) p175
  have p179 : D S ⟨2,3⟩ ⟨7,9⟩ := three (x:=⟨2,3⟩) (y:=⟨7,9⟩) (cat (cat (rev p174) (rev p178)) p159) (cat (cat (rev p175) p163) p172) (cat (rev p176) p177)
  have p180 : D S ⟨1,3⟩ ⟨2,3⟩ := two (x:=⟨1,3⟩) (y:=⟨2,3⟩) (cat (rev p174) (rev p178)) (cat p179 p176)
  exact p180

def Adj (t : ℕ) (P : ℕ → Prop) : Prop := P (3*t+1) ↔ P (3*t+2)
theorem adj (a : D S ⟨1,9⟩ ⟨8,81⟩) : Serves S Adj := by
  apply (comparison a).map
  intro t P i g
  unfold Adj
  rw [Nat.add_comm _ 1,Nat.add_comm _ 2]
  exact g

theorem single_adj : Serves Single Adj := adj first

#print axioms Pack.up
#print axioms Pack.both
#print axioms Pack.reindex
#print axioms Serves.map
#print axioms Serves.pair
#print axioms Serves.pull
#print axioms rev
#print axioms cat
#print axioms step
#print axioms two
#print axioms three
#print axioms first
#print axioms comparison
#print axioms adj
#print axioms single_adj
end CollatzConjecture.Row314RelayBounded
