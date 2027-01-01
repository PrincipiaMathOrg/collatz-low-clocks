import Collatz.Community.Ledger.B09M9Descent

/-! Direct B09 comparisons on ternary progressions under the original
lower M9 hypothesis. Each leaf joins the two labels by earlier free
comparisons. The proof does not use any interval hypothesis. -/
namespace CollatzConjecture.B09Ternary149
open B09BottomDescent AdjacentSmoothTransport B09ShiftRank
open B09NestedFork (Cert)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

private def Covers (P : ℕ → Prop) (a d : ℕ) : Prop :=
  ∀ t, ((a+d*t)%19683≠7196 ∧ (a+d*t)%59049≠53123) → Below P (b9 (a+d*t)) → Q P (b9 (a+d*t))

private theorem split3 {P : ℕ → Prop} {a d : ℕ}
    (a0 : Covers P a (3*d)) (a1 : Covers P (a+d) (3*d))
    (a2 : Covers P (a+2*d) (3*d)) : Covers P a d := by
  intro t
  obtain ⟨u,h⟩ : ∃ u : ℕ, t=3*u ∨ t=1+3*u ∨ t=2+3*u := ⟨t/3,by omega⟩
  rcases h with h|h|h
  · rw [show a+d*t=a+3*d*u by rw [h]; ring]
    exact a0 u
  · rw [show a+d*t=a+d+3*d*u by rw [h]; ring]
    exact a1 u
  · rw [show a+d*t=a+2*d+3*d*u by rw [h]; ring]
    exact a2 u

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

private theorem r149d2187 : Covers P 149 2187 := by
  intro t _
  exact B09M9Descent.one inv
    ⟨149, 0, 7, .path [.row 41375134 26 2, .row 23273515 22 4]⟩
    (by decide +kernel) t

private theorem r878d2187 : Covers P 878 2187 := by
  intro t _
  exact B09M9Descent.one inv
    ⟨878, 0, 7, .path [.row 121350862 25 2, .row 86391388 15 8, .row 136519723 22 4]⟩
    (by decide +kernel) t

private theorem r1607d6561 : Covers P 1607 6561 := by
  intro t _
  exact B09M9Descent.one inv
    ⟨1607, 0, 8, .path [.row 148009438 26 2, .row 249765931 22 5]⟩
    (by decide +kernel) t

private theorem r3794d6561 : Covers P 3794 6561 := by
  intro t _
  exact B09M9Descent.one inv
    ⟨3794, 0, 8, .path [.row 698672062 27 2, .row 663192622 19 7, .row 589504555 22 5]⟩
    (by decide +kernel) t

private theorem r5981d177147 : Covers P 5981 177147 := by
  intro t _
  exact B09M9Descent.one inv
    ⟨5981, 0, 11, .path [.row 326318590 30 2, .row 929243179 22 8]⟩
    (by decide +kernel) t

private theorem r65030d177147 : Covers P 65030 177147 := by
  intro t _
  exact B09M9Descent.one inv
    ⟨65030, 0, 11, .path [.row 1773772030 29 2, .row 5321316106 29 3, .row 2130929866 15 11, .row 8090874334 9 16]⟩
    (by decide +kernel) t

private theorem r124079d177147 : Covers P 124079 177147 := by
  intro t _
  exact B09M9Descent.one inv
    ⟨124079, 0, 11, .path [.row 13537539064 31 2, .row 9637564438 21 8, .row 19275128875 22 8]⟩
    (by decide +kernel) t

private theorem r5981d59049 : Covers P 5981 59049 :=
  split3 (a:=5981) (d:=59049) (r5981d177147 inv) (r65030d177147 inv) (r124079d177147 inv)

private theorem r25664d59049 : Covers P 25664 59049 := by
  intro t _
  exact B09M9Descent.one inv
    ⟨25664, 0, 10, .path [.row 1050045310 28 2, .row 1993445398 21 7, .row 3986890795 22 7]⟩
    (by decide +kernel) t

private theorem r45347d59049 : Covers P 45347 59049 := by
  intro t _
  exact B09M9Descent.one inv
    ⟨45347, 0, 10, .path [.row 3710703358 29 2, .row 7044538411 22 7]⟩
    (by decide +kernel) t

private theorem r5981d19683 : Covers P 5981 19683 :=
  split3 (a:=5981) (d:=19683) (r5981d59049 inv) (r25664d59049 inv) (r45347d59049 inv)

private theorem r12542d19683 : Covers P 12542 19683 := by
  intro t _
  exact B09M9Descent.one inv
    ⟨12542, 0, 9, .path [.row 1539523198 28 2, .row 1233009244 15 10, .row 1948459051 22 6]⟩
    (by decide +kernel) t

private theorem r19103d19683 : Covers P 19103 19683 := by
  intro t _
  exact B09M9Descent.one inv
    ⟨19103, 0, 9, .path [.row 1172414782 27 2, .row 2967674923 22 6]⟩
    (by decide +kernel) t

private theorem r5981d6561 : Covers P 5981 6561 :=
  split3 (a:=5981) (d:=6561) (r5981d19683 inv) (r12542d19683 inv) (r19103d19683 inv)

private theorem r1607d2187 : Covers P 1607 2187 :=
  split3 (a:=1607) (d:=2187) (r1607d6561 inv) (r3794d6561 inv) (r5981d6561 inv)

private theorem r149d729 : Covers P 149 729 :=
  split3 (a:=149) (d:=729) (r149d2187 inv) (r878d2187 inv) (r1607d2187 inv)

private theorem r392d729 : Covers P 392 729 := by
  intro t _
  exact B09M9Descent.one inv
    ⟨392, 0, 6, .path [.row 81362998 24 2, .row 68650030 19 5, .row 61022251 22 3]⟩
    (by decide +kernel) t

private theorem r635d19683 : Covers P 635 19683 := by
  intro t _
  exact B09M9Descent.one inv
    ⟨635, 0, 9, .path [.row 39020635 27 2, .row 98770987 22 6]⟩
    (by decide +kernel) t

private theorem r7196d19683 : Covers P 7196 19683 := by
  intro t h
  exact False.elim (by omega)

private theorem r13757d177147 : Covers P 13757 177147 := by
  intro t _
  exact B09M9Descent.one inv
    ⟨13757, 0, 11, .path [.row 3002051566 32 2, .row 2137202731 22 8]⟩
    (by decide +kernel) t

private theorem r72806d177147 : Covers P 72806 177147 := by
  intro t _
  exact B09M9Descent.one inv
    ⟨72806, 0, 11, .path [.row 7943476726 31 2, .row 11310145579 22 8]⟩
    (by decide +kernel) t

private theorem r131855d1594323 : Covers P 131855 1594323 := by
  intro t _
  exact B09M9Descent.one inv
    ⟨131855, 0, 13, .path [.row 6393745630 33 2, .row 12787491259 34 2, .row 25574982526 35 2, .row 20483088427 22 10]⟩
    (by decide +kernel) t

private theorem r663296d1594323 : Covers P 663296 1594323 := by
  intro t _
  exact B09M9Descent.one inv
    ⟨663296, 0, 13, .path [.row 128654197624 35 2, .row 65204730460 15 14, .row 103039574059 22 10]⟩
    (by decide +kernel) t

private theorem r1194737d1594323 : Covers P 1194737 1594323 := by
  intro t _
  exact B09M9Descent.one inv
    ⟨1194737, 0, 13, .path [.row 115866706366 34 2, .row 185596059691 22 10]⟩
    (by decide +kernel) t

private theorem r131855d531441 : Covers P 131855 531441 :=
  split3 (a:=131855) (d:=531441) (r131855d1594323 inv) (r663296d1594323 inv) (r1194737d1594323 inv)

private theorem r309002d531441 : Covers P 309002 531441 := by
  intro t _
  exact B09M9Descent.one inv
    ⟨309002, 0, 12, .path [.row 22475520334 32 2, .row 44951040667 33 2, .row 64002555964 24 8]⟩
    (by decide +kernel) t

private theorem r486149d531441 : Covers P 486149 531441 := by
  intro t _
  exact B09M9Descent.one inv
    ⟨486149, 0, 12, .path [.row 70720844446 33 2, .row 59670712504 28 5, .row 75520745515 22 9]⟩
    (by decide +kernel) t

private theorem r131855d177147 : Covers P 131855 177147 :=
  split3 (a:=131855) (d:=177147) (r131855d531441 inv) (r309002d531441 inv) (r486149d531441 inv)

private theorem r13757d59049 : Covers P 13757 59049 :=
  split3 (a:=13757) (d:=59049) (r13757d177147 inv) (r72806d177147 inv) (r131855d177147 inv)

private theorem r33440d59049 : Covers P 33440 59049 := by
  intro t _
  exact B09M9Descent.one inv
    ⟨33440, 0, 10, .path [.row 5472764146 30 2, .row 6926467132 24 6]⟩
    (by decide +kernel) t

private theorem r53123d59049 : Covers P 53123 59049 := by
  intro t h
  exact False.elim (by omega)

private theorem r13757d19683 : Covers P 13757 19683 :=
  split3 (a:=13757) (d:=19683) (r13757d59049 inv) (r33440d59049 inv) (r53123d59049 inv)

private theorem r635d6561 : Covers P 635 6561 :=
  split3 (a:=635) (d:=6561) (r635d19683 inv) (r7196d19683 inv) (r13757d19683 inv)

private theorem r2822d6561 : Covers P 2822 6561 := by
  intro t _
  exact B09M9Descent.one inv
    ⟨2822, 0, 8, .path [.row 519715090 27 2, .row 702407602 10 13, .row 123330826 17 7, .row 584679484 24 4]⟩
    (by decide +kernel) t

private theorem r5009d59049 : Covers P 5009 59049 := by
  intro t _
  exact B09M9Descent.one inv
    ⟨5009, 0, 10, .path [.row 819882910 30 2, .row 461184139 26 4, .row 1037664316 24 6]⟩
    (by decide +kernel) t

private theorem r24692d59049 : Covers P 24692 59049 := by
  intro t _
  exact B09M9Descent.one inv
    ⟨24692, 0, 10, .path [.row 2020554190 29 2, .row 3835895851 22 7]⟩
    (by decide +kernel) t

private theorem r44375d177147 : Covers P 44375 177147 := by
  intro t _
  exact B09M9Descent.one inv
    ⟨44375, 0, 11, .path [.row 9683111800 32 2, .row 1938809098 17 10, .row 9191391292 24 7]⟩
    (by decide +kernel) t

private theorem r103424d177147 : Covers P 103424 177147 := by
  intro t _
  exact B09M9Descent.one inv
    ⟨103424, 0, 11, .path [.row 5642003422 30 2, .row 11284006843 31 2, .row 21421981756 24 7]⟩
    (by decide +kernel) t

private theorem r162473d177147 : Covers P 162473 177147 := by
  intro t _
  exact B09M9Descent.one inv
    ⟨162473, 0, 11, .path [.row 17726457790 31 2, .row 25239429163 22 8]⟩
    (by decide +kernel) t

private theorem r44375d59049 : Covers P 44375 59049 :=
  split3 (a:=44375) (d:=59049) (r44375d177147 inv) (r103424d177147 inv) (r162473d177147 inv)

private theorem r5009d19683 : Covers P 5009 19683 :=
  split3 (a:=5009) (d:=19683) (r5009d59049 inv) (r24692d59049 inv) (r44375d59049 inv)

private theorem r11570d19683 : Covers P 11570 19683 := by
  intro t _
  exact B09M9Descent.one inv
    ⟨11570, 0, 9, .path [.row 1420218550 28 2, .row 1797464107 22 6]⟩
    (by decide +kernel) t

private theorem r18131d19683 : Covers P 18131 19683 := by
  intro t _
  exact B09M9Descent.one inv
    ⟨18131, 0, 9, .path [.row 4451049838 29 2, .row 1782430300 15 10, .row 2816679979 22 6]⟩
    (by decide +kernel) t

private theorem r5009d6561 : Covers P 5009 6561 :=
  split3 (a:=5009) (d:=6561) (r5009d19683 inv) (r11570d19683 inv) (r18131d19683 inv)

private theorem r635d2187 : Covers P 635 2187 :=
  split3 (a:=635) (d:=2187) (r635d6561 inv) (r2822d6561 inv) (r5009d6561 inv)

private theorem r1364d2187 : Covers P 1364 2187 := by
  intro t _
  exact B09M9Descent.one inv
    ⟨1364, 0, 7, .path [.row 376919452 26 2, .row 339610546 10 12, .row 59629834 17 6, .row 282689596 24 3]⟩
    (by decide +kernel) t

private theorem r2093d6561 : Covers P 2093 6561 := by
  intro t _
  exact B09M9Descent.one inv
    ⟨2093, 0, 8, .path [.row 72280756 23 3, .row 385497370 27 2, .row 260504542 9 13]⟩
    (by decide +kernel) t

private theorem r4280d6561 : Covers P 4280 6561 := by
  intro t _
  exact B09M9Descent.one inv
    ⟨4280, 0, 8, .path [.row 147778228 23 3, .row 788150548 27 2, .row 665002027 22 5]⟩
    (by decide +kernel) t

private theorem r6467d6561 : Covers P 6467 6561 := by
  intro t _
  exact B09M9Descent.one inv
    ⟨6467, 0, 8, .path [.row 223275700 23 3, .row 595401868 26 2]⟩
    (by decide +kernel) t

private theorem r2093d2187 : Covers P 2093 2187 :=
  split3 (a:=2093) (d:=2187) (r2093d6561 inv) (r4280d6561 inv) (r6467d6561 inv)

private theorem r635d729 : Covers P 635 729 :=
  split3 (a:=635) (d:=729) (r635d2187 inv) (r1364d2187 inv) (r2093d2187 inv)

private theorem r149d243 : Covers P 149 243 :=
  split3 (a:=149) (d:=243) (r149d729 inv) (r392d729 inv) (r635d729 inv)

/-- A failure on 149 mod 243 belongs to one of two narrower
progressions or gives a strictly earlier M9 failure. -/
theorem reduce149 (j : ℕ) (base : j%243=149) (bad : ¬Q P (b9 j)) :
    j%19683=7196 ∨ j%59049=53123 ∨ B09M9Descent.Lower P j := by
  by_cases h : j%19683=7196
  · exact Or.inl h
  by_cases k : j%59049=53123
  · exact Or.inr (Or.inl k)
  right
  right
  apply B09M9Descent.descent bad
  obtain ⟨t,rfl⟩ : ∃ t : ℕ, j=149+243*t := ⟨j/243,by omega⟩
  exact r149d243 inv t ⟨h,k⟩

/-- No interval hypothesis is needed on this entire progression. -/
theorem close149 (t : ℕ) (below : Below P (b9 (149+729*t))) :
    Q P (b9 (149+729*t)) :=
  r149d729 inv t (by omega) below

theorem close149Descent (t : ℕ) (bad : ¬Q P (b9 (149+729*t))) :
    B09M9Descent.Lower P (149+729*t) :=
  B09M9Descent.descent bad (close149 inv t)

end CollatzConjecture.B09Ternary149
