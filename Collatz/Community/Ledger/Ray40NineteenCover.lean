import Collatz.Community.Ledger.RayFortyReturns

/- Finite factor certificate for n-ad8ab53a7b. F is false and G is true
as in @kelvinleung's RayFortyReturns. Every remaining state has a strict
upper bound on the letters needed until some listed factor has occurred.
The proof is a directed acyclic graph. Each branch either recognizes
a terminal word or drops a prefix and passes to a smaller bound. -/
namespace CollatzConjecture.Ray40NineteenCover
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

local notation "F" => false
local notation "G" => true

def HasFactor (H : List Bool → Prop) (w : List Bool) : Prop :=
  ∃ u a v : List Bool, w=u++(a++v) ∧ H a

private def Ready (H : List Bool → Prop) (s : List Bool) (n : ℕ) : Prop :=
  ∀ t : List Bool, n≤t.length → HasFactor H (s++t)

private theorem found {H : List Bool → Prop} {s : List Bool} {n : ℕ}
    (hit : H s) : Ready H s n := fun t _ => ⟨[],s,t,rfl,hit⟩

private theorem skipPrefix {H : List Bool → Prop} {s : List Bool} {n : ℕ}
    (u : List Bool) (h : Ready H s n) : Ready H (u++s) n := by
  intro t ht
  obtain ⟨p,a,v,eq,hit⟩ := h t ht
  refine ⟨u++p,a,v,?_,hit⟩
  rw [List.append_assoc,eq,List.append_assoc]

private theorem weaken {H : List Bool → Prop} {s : List Bool} {m n : ℕ}
    (h : Ready H s m) (le : m≤n) : Ready H s n :=
  fun t ht => h t (le.trans ht)

private theorem branch {H : List Bool → Prop} {s : List Bool} {n : ℕ}
    (a : Ready H (s++[F]) n) (b : Ready H (s++[G]) n) : Ready H s (n+1) := by
  intro t ht
  cases t with
  | nil => simp at ht
  | cons y t =>
    rw [List.length_cons] at ht
    cases y
    · have h := a t (by omega)
      rw [List.append_assoc] at h
      exact h
    · have h := b t (by omega)
      rw [List.append_assoc] at h
      exact h

theorem cover19 (H : List Bool → Prop)
    (r0 : H [F,F,G,F,G])
    (r1 : H [F,G,G,F,G,G])
    (r2 : H [G,F,G,G,G,F,F])
    (r3 : H [G,F,G,G,G,G,G])
    (r4 : H [G,F,G,F,F,G,G])
    (r5 : H [F,F,F,F,F,F,G])
    (r6 : H [G,G,F,F,F,F,F])
    (r7 : H [F,F,F,F,G,G,G])
    (r8 : H [G,G,F,F,G,G,G])
    (r9 : H [G,G,G,G,F,G,G])
    (r10 : H [G,G,F,F,F,F,G])
    (r11 : H [F,G,G,G,G,F,F,G])
    (r12 : H [F,F,G,G,G,G,F,G])
    (r13 : H [G,F,G,G,G,G,F,G])
    (r14 : H [F,F,F,F,G,G,F,G])
    (r15 : H [F,F,G,G,F,G,F,G])
    (r16 : H [G,G,G,G,F,F,F,G])
    (r17 : H [F,G,F,F,G,F,F,G])
    (r18 : H [F,F,F,G,G,F,F,G])
    (r19 : H [G,F,G,F,G,G,G,G])
    (r20 : H [G,F,G,F,G,G,F,F])
    (r21 : H [G,G,F,F,F,G,F,F])
    (r22 : H [F,G,F,G,G,G,F,G])
    (r23 : H [G,G,G,G,G,F,F,G])
    (r24 : H [G,G,F,G,F,F,F,G])
    (r25 : H [G,G,F,G,G,F,F,G])
    (r26 : H [F,F,G,F,F,G,G,G])
    (r27 : H [F,G,F,F,G,F,F,F])
    (r28 : H [F,G,F,F,F,G,G,G])
    (r29 : H [F,F,G,G,F,F,F,G])
    (r30 : H [G,F,F,G,F,F,G,G])
    (r31 : H [G,F,G,F,F,F,F,G])
    (r32 : H [F,F,G,G,G,F,F,G])
    (r33 : H [G,F,F,F,F,F,G,F])
    (r34 : H [F,F,G,F,F,F,F,F])
    (r35 : H [G,G,F,F,F,G,G,G])
    (r36 : H [G,F,F,F,G,F,F,F])
    (r37 : H [F,F,F,F,G,F,F,G])
    (r38 : H [F,G,G,G,F,G,G,G])
    (r39 : H [G,F,G,G,F,F,F,G])
    (r40 : H [G,G,F,G,F,G,F,G,G])
    (r41 : H [G,F,G,F,G,F,F,F,G])
    (r42 : H [G,F,F,G,F,F,F,F,G])
    (r43 : H [F,G,G,G,G,G,G,F,G])
    (r44 : H [F,F,G,G,G,G,G,F,G])
    (r45 : H [F,G,G,G,F,G,G,F,G])
    (r46 : H [G,F,F,G,G,F,F,G,G])
    (r47 : H [F,G,F,F,F,G,F,F,G])
    (r48 : H [G,G,F,G,F,G,G,F,G])
    (r49 : H [F,G,F,G,F,G,F,G,G])
    (r50 : H [F,G,G,F,G,F,F,F,F])
    (r51 : H [G,G,F,G,F,G,F,G,F])
    (r52 : H [G,G,G,G,G,G,G,G,G])
    (r53 : H [G,G,G,G,G,G,G,F,G,F])
    (r54 : H [G,F,G,F,F,F,F,F,G,G])
    (r55 : H [F,G,F,G,F,F,F,F,F,F])
    (r56 : H [F,F,F,G,G,F,G,F,F,G])
    (r57 : H [F,F,G,G,F,F,G,F,F,F])
    (r58 : H [F,F,F,F,F,F,F,F,F,F])
    (r59 : H [F,G,F,G,F,G,F,G,F,G])
    (r60 : H [F,F,F,G,F,F,F,F,G,F,F])
    {w : List Bool} (len : 19≤w.length) : HasFactor H w := by
  have p0 : Ready H [F,F,F,F,F,F,F,F,F] 1 :=
    branch (found r58) (skipPrefix [F,F,F] (found r5))
  have p1 : Ready H [F,F,F,F,F,F,F,F] 2 :=
    branch p0 (skipPrefix [F,F] (found r5))
  have p2 : Ready H [F,F,F,F,F,F,F] 3 :=
    branch p1 (skipPrefix [F] (found r5))
  have p3 : Ready H [F,F,F,F,F,F] 4 :=
    branch p2 (found r5)
  have p4 : Ready H [F,F,F,G,F,F,F,F,G,F] 1 :=
    branch (found r60) (skipPrefix [F,F,F,G,F,F] (found r0))
  have p5 : Ready H [G,G,F,F,F,F] 1 :=
    branch (found r6) (found r10)
  have p6 : Ready H [F,F,G,G,F,F,F] 2 :=
    branch (skipPrefix [F,F] p5) (found r29)
  have p7 : Ready H [F,F,F,G,G,F,F] 3 :=
    branch (skipPrefix [F] p6) (found r18)
  have p8 : Ready H [F,F,F,F,G,G,F] 4 :=
    branch (skipPrefix [F] p7) (found r14)
  have p9 : Ready H [F,F,F,F,G,G] 5 :=
    branch p8 (found r7)
  have p10 : Ready H [F,F,F,G,F,F,F,F,G] 6 :=
    branch (weaken (n:=5) p4 (by decide)) (skipPrefix [F,F,F,G] p9)
  have p11 : Ready H [F,F,F,G,F,F,F,F] 7 :=
    branch (skipPrefix [F] (found r34)) p10
  have p12 : Ready H [F,G,F,F,F,G,F,F] 1 :=
    branch (skipPrefix [F] (found r36)) (found r47)
  have p13 : Ready H [F,G,F,F,F,G,F] 2 :=
    branch p12 (skipPrefix [F,G,F] (found r0))
  have p14 : Ready H [F,G,G,F,G,F,F,F] 1 :=
    branch (found r50) (skipPrefix [F] (found r24))
  have p15 : Ready H [F,F,F,G,G,F,G,F,F] 2 :=
    branch (skipPrefix [F,F] p14) (found r56)
  have p16 : Ready H [F,F,F,G,G,F,G,F] 3 :=
    branch p15 (skipPrefix [F] (found r15))
  have p17 : Ready H [F,F,F,G,G,F,G] 4 :=
    branch p16 (skipPrefix [F,F] (found r1))
  have p18 : Ready H [F,F,F,G,G,F] 5 :=
    branch (weaken (n:=4) p7 (by decide)) p17
  have p19 : Ready H [F,G,F,F,F,G,G] 6 :=
    branch (skipPrefix [F,G] p18) (found r28)
  have p20 : Ready H [F,G,F,F,F,G] 7 :=
    branch (weaken (n:=6) p13 (by decide)) p19
  have p21 : Ready H [F,F,F,G,F,F,F] 8 :=
    branch p11 (skipPrefix [F,F] p20)
  have p22 : Ready H [F,F,F,F,G,F,F] 9 :=
    branch (skipPrefix [F] p21) (found r37)
  have p23 : Ready H [F,F,F,F,G,F] 10 :=
    branch p22 (skipPrefix [F,F] (found r0))
  have p24 : Ready H [F,F,F,F,G] 11 :=
    branch p23 (weaken (n:=10) p9 (by decide))
  have p25 : Ready H [F,F,F,F,F] 12 :=
    branch (weaken (n:=11) p3 (by decide)) (skipPrefix [F] p24)
  have p26 : Ready H [F,F,F,F] 13 :=
    branch p25 (weaken (n:=12) p24 (by decide))
  have p27 : Ready H [F,G,F,F,G,F,F] 1 :=
    branch (found r27) (found r17)
  have p28 : Ready H [F,G,F,F,G,F] 2 :=
    branch p27 (skipPrefix [F,G] (found r0))
  have p29 : Ready H [G,F,F,G,F,F,G] 3 :=
    branch (skipPrefix [G,F] p28) (found r30)
  have p30 : Ready H [F,F,G,G,F,F,G,F,F] 4 :=
    branch (found r57) (skipPrefix [F,F,G] p29)
  have p31 : Ready H [F,F,G,G,F,F,G,F] 5 :=
    branch p30 (skipPrefix [F,F,G,G] (found r0))
  have p32 : Ready H [G,F,F,G,G,F,F,G] 6 :=
    branch (skipPrefix [G] p31) (found r46)
  have p33 : Ready H [G,F,F,G,G,F,F] 7 :=
    branch (skipPrefix [G] (weaken (n:=6) p6 (by decide))) p32
  have p34 : Ready H [G,F,G,F,F,G] 3 :=
    branch (skipPrefix [G] p28) (found r4)
  have p35 : Ready H [F,G,G,F,G,F,F] 4 :=
    branch (weaken (n:=3) p14 (by decide)) (skipPrefix [F,G] p34)
  have p36 : Ready H [F,F,G,G,F,G,F] 5 :=
    branch (skipPrefix [F] p35) (found r15)
  have p37 : Ready H [F,F,G,G,F,G] 6 :=
    branch p36 (skipPrefix [F] (found r1))
  have p38 : Ready H [G,F,F,G,G,F] 8 :=
    branch p33 (skipPrefix [G] (weaken (n:=7) p37 (by decide)))
  have p39 : Ready H [F,F,G,F,F,G,G] 9 :=
    branch (skipPrefix [F,F] p38) (found r26)
  have p40 : Ready H [F,F,G,F,F,G] 10 :=
    branch (skipPrefix [F] (weaken (n:=9) p28 (by decide))) p39
  have p41 : Ready H [F,F,F,G,F,F] 11 :=
    branch (weaken (n:=10) p21 (by decide)) (skipPrefix [F] p40)
  have p42 : Ready H [F,F,F,G,F] 12 :=
    branch p41 (skipPrefix [F] (found r0))
  have p43 : Ready H [G,G,F,F,F,G,F] 1 :=
    branch (found r21) (skipPrefix [G,G,F] (found r0))
  have p44 : Ready H [G,G,F,F,F,G,G] 6 :=
    branch (skipPrefix [G,G] p18) (found r35)
  have p45 : Ready H [G,G,F,F,F,G] 7 :=
    branch (weaken (n:=6) p43 (by decide)) p44
  have p46 : Ready H [G,G,F,F,F] 8 :=
    branch (weaken (n:=7) p5 (by decide)) p45
  have p47 : Ready H [F,F,G,G,G,F,F] 9 :=
    branch (skipPrefix [F,F,G] p46) (found r32)
  have p48 : Ready H [G,F,G,F,F,F,F,F,G] 1 :=
    branch (skipPrefix [G,F] (found r33)) (found r54)
  have p49 : Ready H [G,F,G,F,F,F,F,F] 5 :=
    branch (skipPrefix [G,F,G] p3) (weaken (n:=4) p48 (by decide))
  have p50 : Ready H [G,F,G,F,F,F,F] 6 :=
    branch p49 (found r31)
  have p51 : Ready H [G,G,F,G,F,F,F] 7 :=
    branch (skipPrefix [G] p50) (found r24)
  have p52 : Ready H [G,G,F,G,F,F] 8 :=
    branch p51 (skipPrefix [G] (weaken (n:=7) p34 (by decide)))
  have p53 : Ready H [F,G,F,G,F,F,F,F,F] 2 :=
    branch (found r55) (skipPrefix [F] p48)
  have p54 : Ready H [F,G,F,G,F,F,F,F] 3 :=
    branch p53 (skipPrefix [F] (found r31))
  have p55 : Ready H [G,F,G,F,G,F,F,F] 4 :=
    branch (skipPrefix [G] p54) (found r41)
  have p56 : Ready H [G,F,G,F,G,F,F] 5 :=
    branch p55 (skipPrefix [G,F] (weaken (n:=4) p34 (by decide)))
  have p57 : Ready H [G,G,F,G,F,G,F,G] 1 :=
    branch (found r51) (found r40)
  have p58 : Ready H [G,G,F,G,F,G,F] 6 :=
    branch (skipPrefix [G] p56) (weaken (n:=5) p57 (by decide))
  have p59 : Ready H [G,G,F,G,F,G,G,F] 1 :=
    branch (skipPrefix [G] (found r20)) (found r48)
  have p60 : Ready H [F,G,F,G,G,G,F] 1 :=
    branch (skipPrefix [F] (found r2)) (found r22)
  have p61 : Ready H [G,F,G,F,G,G,G] 2 :=
    branch (skipPrefix [G] p60) (found r19)
  have p62 : Ready H [G,G,F,G,F,G,G] 3 :=
    branch (weaken (n:=2) p59 (by decide)) (skipPrefix [G] p61)
  have p63 : Ready H [G,G,F,G,F,G] 7 :=
    branch p58 (weaken (n:=6) p62 (by decide))
  have p64 : Ready H [G,G,F,G,F] 9 :=
    branch p52 (weaken (n:=8) p63 (by decide))
  have p65 : Ready H [G,F,G,G,F,F,F] 2 :=
    branch (skipPrefix [G,F] p5) (found r39)
  have p66 : Ready H [G,G,F,G,G,F,F] 3 :=
    branch (skipPrefix [G] p65) (found r25)
  have p67 : Ready H [F,G,G,G,F,G,G,F] 4 :=
    branch (skipPrefix [F,G] p66) (found r45)
  have p68 : Ready H [F,G,G,G,F,G,G] 5 :=
    branch p67 (found r38)
  have p69 : Ready H [F,G,G,G,F,G] 10 :=
    branch (skipPrefix [F,G] p64) (weaken (n:=9) p68 (by decide))
  have p70 : Ready H [F,F,G,G,G,F] 11 :=
    branch (weaken (n:=10) p47 (by decide)) (skipPrefix [F] p69)
  have p71 : Ready H [G,G,G,G,F,F,F] 2 :=
    branch (skipPrefix [G,G] p5) (found r16)
  have p72 : Ready H [F,G,G,G,G,F,F] 3 :=
    branch (skipPrefix [F] p71) (found r11)
  have p73 : Ready H [F,F,G,G,G,G,F] 4 :=
    branch (skipPrefix [F] p72) (found r12)
  have p74 : Ready H [G,G,G,G,G,F,F] 3 :=
    branch (skipPrefix [G] p71) (found r23)
  have p75 : Ready H [F,F,G,G,G,G,G,F] 4 :=
    branch (skipPrefix [F,F] p74) (found r44)
  have p76 : Ready H [F,G,G,G,G,G,G,F] 4 :=
    branch (skipPrefix [F,G] p74) (found r43)
  have p77 : Ready H [G,G,G,G,G,G,G,F,G] 1 :=
    branch (found r53) (skipPrefix [G,G,G] (found r9))
  have p78 : Ready H [G,G,G,G,G,G,G,F] 4 :=
    branch (skipPrefix [G,G] p74) (weaken (n:=3) p77 (by decide))
  have p79 : Ready H [G,G,G,G,G,G,G,G] 5 :=
    branch (skipPrefix [G] p78) (found r52)
  have p80 : Ready H [G,G,G,G,G,G,G] 6 :=
    branch (weaken (n:=5) p78 (by decide)) p79
  have p81 : Ready H [F,G,G,G,G,G,G] 7 :=
    branch (weaken (n:=6) p76 (by decide)) (skipPrefix [F] p80)
  have p82 : Ready H [F,F,G,G,G,G,G] 8 :=
    branch (weaken (n:=7) p75 (by decide)) (skipPrefix [F] p81)
  have p83 : Ready H [F,F,G,G,G,G] 9 :=
    branch (weaken (n:=8) p73 (by decide)) p82
  have p84 : Ready H [F,F,G,G,G] 12 :=
    branch p70 (weaken (n:=11) p83 (by decide))
  have p85 : Ready H [F,F,F,G,G] 13 :=
    branch (weaken (n:=12) p18 (by decide)) (skipPrefix [F] p84)
  have p86 : Ready H [F,F,F,G] 14 :=
    branch (weaken (n:=13) p42 (by decide)) p85
  have p87 : Ready H [F,F,F] 15 :=
    branch (weaken (n:=14) p26 (by decide)) p86
  have p88 : Ready H [F,F,G,F,F,F,F] 12 :=
    branch (found r34) (skipPrefix [F,F,G] p24)
  have p89 : Ready H [F,F,G,F,F,F] 13 :=
    branch p88 (skipPrefix [F] (weaken (n:=12) p20 (by decide)))
  have p90 : Ready H [F,F,G,F,F] 14 :=
    branch p89 (weaken (n:=13) p40 (by decide))
  have p91 : Ready H [F,F,G,F] 15 :=
    branch p90 (found r0)
  have p92 : Ready H [G,G,F,F,G,G] 9 :=
    branch (skipPrefix [G] p38) (found r8)
  have p93 : Ready H [F,F,G,G,F,F,G] 10 :=
    branch (weaken (n:=9) p31 (by decide)) (skipPrefix [F,F] p92)
  have p94 : Ready H [F,F,G,G,F,F] 11 :=
    branch (weaken (n:=10) p6 (by decide)) p93
  have p95 : Ready H [F,F,G,G,F] 12 :=
    branch p94 (weaken (n:=11) p37 (by decide))
  have p96 : Ready H [F,F,G,G] 13 :=
    branch p95 p84
  have p97 : Ready H [F,F,G] 16 :=
    branch p91 (weaken (n:=15) p96 (by decide))
  have p98 : Ready H [F,F] 17 :=
    branch (weaken (n:=16) p87 (by decide)) p97
  have p99 : Ready H [G,F,F,F,F,F,G] 6 :=
    branch (found r33) (skipPrefix [G,F] p9)
  have p100 : Ready H [G,F,F,F,F,F] 7 :=
    branch (skipPrefix [G] (weaken (n:=6) p3 (by decide))) p99
  have p101 : Ready H [G,F,F,F,F] 12 :=
    branch (weaken (n:=11) p100 (by decide)) (skipPrefix [G] p24)
  have p102 : Ready H [F,G,F,F,F] 13 :=
    branch (skipPrefix [F] p101) (weaken (n:=12) p20 (by decide))
  have p103 : Ready H [G,F,F,G,G] 13 :=
    branch (weaken (n:=12) p38 (by decide)) (skipPrefix [G] p84)
  have p104 : Ready H [F,G,F,F,G] 14 :=
    branch (weaken (n:=13) p28 (by decide)) (skipPrefix [F] p103)
  have p105 : Ready H [F,G,F,F] 15 :=
    branch (weaken (n:=14) p102 (by decide)) p104
  have p106 : Ready H [F,G,F,G,F,F,F] 8 :=
    branch (weaken (n:=7) p54 (by decide)) (skipPrefix [F,G] p20)
  have p107 : Ready H [F,G,F,G,F,F] 9 :=
    branch p106 (skipPrefix [F] (weaken (n:=8) p34 (by decide)))
  have p108 : Ready H [F,G,F,G,F,G,F,G,F] 6 :=
    branch (skipPrefix [F,G,F] p56) (found r59)
  have p109 : Ready H [F,G,F,G,F,G,F,G] 7 :=
    branch p108 (found r49)
  have p110 : Ready H [F,G,F,G,F,G,F] 8 :=
    branch (skipPrefix [F] (weaken (n:=7) p56 (by decide))) p109
  have p111 : Ready H [F,G,G,F,G,F] 8 :=
    branch (weaken (n:=7) p35 (by decide)) (skipPrefix [F] p63)
  have p112 : Ready H [F,G,G,F,G] 9 :=
    branch p111 (found r1)
  have p113 : Ready H [G,F,G,F,G,G,F] 10 :=
    branch (found r20) (skipPrefix [G,F,G] p112)
  have p114 : Ready H [G,F,G,F,G,G] 11 :=
    branch p113 (weaken (n:=10) p61 (by decide))
  have p115 : Ready H [F,G,F,G,F,G] 12 :=
    branch (weaken (n:=11) p110 (by decide)) (skipPrefix [F] p114)
  have p116 : Ready H [F,G,F,G,F] 13 :=
    branch (weaken (n:=12) p107 (by decide)) p115
  have p117 : Ready H [G,F,F,G,F,F,F,F] 1 :=
    branch (skipPrefix [G] (found r34)) (found r42)
  have p118 : Ready H [G,F,F,G,F,F,F] 8 :=
    branch (weaken (n:=7) p117 (by decide)) (skipPrefix [G,F] p20)
  have p119 : Ready H [G,F,F,G,F,F] 9 :=
    branch p118 (weaken (n:=8) p29 (by decide))
  have p120 : Ready H [G,F,F,G,F] 10 :=
    branch p119 (skipPrefix [G] (found r0))
  have p121 : Ready H [G,G,F,F,G] 11 :=
    branch (skipPrefix [G] p120) (weaken (n:=10) p92 (by decide))
  have p122 : Ready H [G,F,G,G,F,F] 12 :=
    branch (weaken (n:=11) p65 (by decide)) (skipPrefix [G,F] p121)
  have p123 : Ready H [G,F,G,G,F] 13 :=
    branch p122 (skipPrefix [G] (weaken (n:=12) p112 (by decide)))
  have p124 : Ready H [G,F,G,G,G,G,F] 4 :=
    branch (skipPrefix [G] p72) (found r13)
  have p125 : Ready H [G,F,G,G,G,G] 5 :=
    branch p124 (found r3)
  have p126 : Ready H [F,G,F,G,G,G] 6 :=
    branch (weaken (n:=5) p60 (by decide)) (skipPrefix [F] p125)
  have p127 : Ready H [F,G,F,G,G] 14 :=
    branch (skipPrefix [F] p123) (weaken (n:=13) p126 (by decide))
  have p128 : Ready H [F,G,F,G] 15 :=
    branch (weaken (n:=14) p116 (by decide)) p127
  have p129 : Ready H [F,G,F] 16 :=
    branch p105 p128
  have p130 : Ready H [G,G,F,F] 12 :=
    branch (weaken (n:=11) p46 (by decide)) p121
  have p131 : Ready H [F,G,G,F] 13 :=
    branch (skipPrefix [F] p130) (weaken (n:=12) p112 (by decide))
  have p132 : Ready H [F,G,G,G,F] 13 :=
    branch (skipPrefix [F,G] p130) (weaken (n:=12) p69 (by decide))
  have p133 : Ready H [G,G,G,G,F,G] 10 :=
    branch (skipPrefix [G,G] p64) (found r9)
  have p134 : Ready H [F,G,G,G,G,F] 11 :=
    branch (weaken (n:=10) p72 (by decide)) (skipPrefix [F] p133)
  have p135 : Ready H [G,G,G,G,G,F] 11 :=
    branch (weaken (n:=10) p74 (by decide)) (skipPrefix [G] p133)
  have p136 : Ready H [F,G,G,G,G,G] 12 :=
    branch (skipPrefix [F] p135) (weaken (n:=11) p81 (by decide))
  have p137 : Ready H [F,G,G,G,G] 13 :=
    branch (weaken (n:=12) p134 (by decide)) p136
  have p138 : Ready H [F,G,G,G] 14 :=
    branch p132 p137
  have p139 : Ready H [F,G,G] 15 :=
    branch (weaken (n:=14) p131 (by decide)) p138
  have p140 : Ready H [F,G] 17 :=
    branch p129 (weaken (n:=16) p139 (by decide))
  have p141 : Ready H [F] 18 :=
    branch p98 p140
  have p142 : Ready H [G,F,F,F,G,F,F] 11 :=
    branch (found r36) (skipPrefix [G,F] p40)
  have p143 : Ready H [G,F,F,F,G,F] 12 :=
    branch p142 (skipPrefix [G,F] (found r0))
  have p144 : Ready H [G,F,F,F,G] 14 :=
    branch (weaken (n:=13) p143 (by decide)) (skipPrefix [G] p85)
  have p145 : Ready H [G,F,F,F] 15 :=
    branch (weaken (n:=14) p101 (by decide)) p144
  have p146 : Ready H [G,F,F,G] 14 :=
    branch (weaken (n:=13) p120 (by decide)) p103
  have p147 : Ready H [G,F,F] 16 :=
    branch p145 (weaken (n:=15) p146 (by decide))
  have p148 : Ready H [G,F,G,F,F,F] 8 :=
    branch (weaken (n:=7) p50 (by decide)) (skipPrefix [G] p20)
  have p149 : Ready H [G,F,G,F,F] 9 :=
    branch p148 (weaken (n:=8) p34 (by decide))
  have p150 : Ready H [G,F,G,F,G,F] 13 :=
    branch (weaken (n:=12) p56 (by decide)) (skipPrefix [G] p115)
  have p151 : Ready H [G,F,G,F,G] 14 :=
    branch p150 (weaken (n:=13) p114 (by decide))
  have p152 : Ready H [G,F,G,F] 15 :=
    branch (weaken (n:=14) p149 (by decide)) p151
  have p153 : Ready H [G,F,G,G,G,F] 11 :=
    branch (found r2) (skipPrefix [G] p69)
  have p154 : Ready H [G,F,G,G,G] 12 :=
    branch p153 (weaken (n:=11) p125 (by decide))
  have p155 : Ready H [G,F,G,G] 14 :=
    branch p123 (weaken (n:=13) p154 (by decide))
  have p156 : Ready H [G,F,G] 16 :=
    branch p152 (weaken (n:=15) p155 (by decide))
  have p157 : Ready H [G,F] 17 :=
    branch p147 p156
  have p158 : Ready H [G,G,F,G,G,F] 10 :=
    branch (weaken (n:=9) p66 (by decide)) (skipPrefix [G,G] p112)
  have p159 : Ready H [G,G,F,G,G] 13 :=
    branch (weaken (n:=12) p158 (by decide)) (skipPrefix [G] p154)
  have p160 : Ready H [G,G,F,G] 14 :=
    branch (weaken (n:=13) p64 (by decide)) p159
  have p161 : Ready H [G,G,F] 15 :=
    branch (weaken (n:=14) p130 (by decide)) p160
  have p162 : Ready H [G,G,G,G,F,F] 12 :=
    branch (weaken (n:=11) p71 (by decide)) (skipPrefix [G,G] p121)
  have p163 : Ready H [G,G,G,G,F] 13 :=
    branch p162 (weaken (n:=12) p133 (by decide))
  have p164 : Ready H [G,G,G,G,G,G] 12 :=
    branch (skipPrefix [G] p135) (weaken (n:=11) p80 (by decide))
  have p165 : Ready H [G,G,G,G,G] 13 :=
    branch (weaken (n:=12) p135 (by decide)) p164
  have p166 : Ready H [G,G,G,G] 14 :=
    branch p163 p165
  have p167 : Ready H [G,G,G] 16 :=
    branch (skipPrefix [G] p161) (weaken (n:=15) p166 (by decide))
  have p168 : Ready H [G,G] 17 :=
    branch (weaken (n:=16) p161 (by decide)) p167
  have p169 : Ready H [G] 18 :=
    branch p157 p168
  have p170 : Ready H [] 19 :=
    branch p141 p169
  exact p170 w len

#print axioms cover19
end CollatzConjecture.Ray40NineteenCover
