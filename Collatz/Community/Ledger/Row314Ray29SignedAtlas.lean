import Collatz.Community.Ledger.Row314UnitContacts

namespace CollatzConjecture.Row314Ray29SignedAtlas
open Row314Ray29Transfer (B)
open Row314CriticalOriginal (old L lp)

set_option maxRecDepth 16384

-- Parameterized version of the physical affine iteration in Ray29SevenChecker.
private def run : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, a, d => (a,d)
  | h+1, a, d =>
    if a%2=0 then run h (a/2) (d/2)
    else run h ((3*a+1)/2) ((3*d)/2)

private theorem step (a w : ℕ) :
    shortcutStep (a+2*w) = if a%2=0 then a/2+w else (3*a+1)/2+3*w := by
  have h : Even (a+2*w) ↔ a%2=0 := by rw [Nat.even_iff]; omega
  simp only [shortcutStep,h]
  split <;> omega

private theorem run_sound (h a d z : ℕ) (div : 2^h ∣ d) :
    shortcutStep^[h] (a+d*z)=(run h a d).1+(run h a d).2*z := by
  induction h generalizing a d with
  | zero => rfl
  | succ h ih =>
    obtain ⟨u,hu⟩ := div
    let w := 2^h*u
    have shape : d=2*w := by rw [hu,pow_succ]; dsimp [w]; ring
    have half : d/2=w := by omega
    have triple : 3*d/2=3*w := by omega
    rw [Function.iterate_succ_apply,show a+d*z=a+2*(w*z) by rw [shape]; ring,step]
    by_cases even : a%2=0
    · simp only [run,ite_eq_left even,half]
      exact ih _ _ ⟨u,rfl⟩
    · simp only [run,ite_eq_right even,triple]
      rw [show 3*(w*z)=(3*w)*z by ring]
      exact ih _ _ ⟨3*u,by dsimp [w]; ring⟩

private abbrev Form := ℕ × ℕ
private def lower (a d : ℕ) : Form := (B a,2972033482752*d)
private def upper (f : Form) : Form := (9*f.1-1,9*f.2)
private def compatible (u v : Form) (h k : ℕ) : Bool := decide
  (u.2%2^h=0 ∧ v.2%2^k=0 ∧ run h u.1 u.2 = run k v.1 v.2)

private theorem compatible_sound {u v : Form} {h k : ℕ} (yes : compatible u v h k=true) (z : ℕ) :
    shortcutStep^[h] (u.1+u.2*z) = shortcutStep^[k] (v.1+v.2*z) := by
  obtain ⟨left,right,common⟩ := of_decide_eq_true yes
  rw [run_sound _ _ _ _ (Nat.dvd_of_mod_eq_zero left),
      run_sound _ _ _ _ (Nat.dvd_of_mod_eq_zero right),common]


private abbrev idx (u : ℕ) := 2^210*u-7

def Ports (t s k : ℕ) (cross : Bool) : Prop :=
  shortcutStep^[234] (B t) = shortcutStep^[k] (if cross then 9*B s-1 else B s) ∧
  shortcutStep^[234] (9*B t-1) = shortcutStep^[k] (if cross then B s else 9*B s-1)

private def Returned (u : ℕ) : Prop := ∃ s k cross, s < idx u ∧ 235 ≤ k ∧ k ≤ 253 ∧
  1000*B s < 987*B (idx u) ∧ Ports (idx u) s k cross
private def OnRay (a d : ℕ) : Prop := ∀ z : ℕ, Returned (a+d*z)
private abbrev M (a d : ℕ) := lower (idx a) (2^210*d)
private abbrev inc (k : ℕ) := 2^(k-24)
private abbrev s0 (a d c k : ℕ) := (inc k*a-c)/d
private abbrev D (a d c k : ℕ) := lower (s0 a d c k) (inc k)

private def valid (a d c k : ℕ) (cross : Bool) : Bool :=
  let m := M a d
  let s := D a d c k
  decide (0 < a ∧ s0 a d c k < idx a ∧ inc k ≤ 2^210*d ∧
    1000*s.1 < 987*m.1 ∧ 1000*s.2 ≤ 987*m.2 ∧ 235 ≤ k ∧ k ≤ 253) &&
    compatible m (if cross then upper s else s) 234 k &&
    compatible (upper m) (if cross then s else upper s) 234 k

private theorem leaf (a d c k : ℕ) (cross : Bool) (ok : valid a d c k cross = true) :
    OnRay a d := by
  obtain ⟨ab, hi⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨bounds, lo⟩ := Bool.and_eq_true_iff.mp ab
  obtain ⟨ha, ord, incLe, price, slope, floorK, cap⟩ := of_decide_eq_true bounds
  intro z
  let s := s0 a d c k+inc k*z
  have fi : idx (a+d*z) = idx a + (2^210*d)*z := by
    have room : 7 ≤ 2^210*a := by
      change 7 ≤ 1645504557321206042154969182557350504982735865633579863348609024*a
      omega
    unfold idx
    rw [Nat.mul_add,←Nat.mul_assoc]
    omega
  have lowId (p q : ℕ) : B (p+q*z) = (lower p q).1+(lower p q).2*z := by
    unfold lower B; dsimp; ring
  have hiId (p q : ℕ) : 9*B (p+q*z)-1 = (upper (lower p q)).1+(upper (lower p q)).2*z := by
    rw [lowId]; unfold upper lower; dsimp
    have positive : 0 < B p := by unfold B; omega
    rw [Nat.mul_add,Nat.mul_assoc 9 (2972033482752*q) z]
    omega
  refine ⟨s,k,cross,?_,floorK,cap,?_,?_⟩
  · rw [fi]
    exact Nat.add_lt_add_of_lt_of_le ord (Nat.mul_le_mul_right z incLe)
  · change 1000*B (s0 a d c k+inc k*z) < 987*B (idx (a+d*z))
    rw [fi,lowId,lowId,Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le price (Nat.mul_le_mul_right z slope)
  · unfold Ports
    rw [fi]
    cases cross <;> constructor
    · change shortcutStep^[234] (B (idx a+(2^210*d)*z)) =
        shortcutStep^[k] (B (s0 a d c k+inc k*z))
      rw [lowId (idx a) (2^210*d),lowId (s0 a d c k) (inc k)]
      exact compatible_sound (u := M a d) (v := D a d c k) (h := 234) (k := k) lo z
    · change shortcutStep^[234] (9*B (idx a+(2^210*d)*z)-1) =
        shortcutStep^[k] (9*B (s0 a d c k+inc k*z)-1)
      rw [hiId (idx a) (2^210*d),hiId (s0 a d c k) (inc k)]
      exact compatible_sound (u := upper (M a d)) (v := upper (D a d c k)) (h := 234) (k := k) hi z
    · change shortcutStep^[234] (B (idx a+(2^210*d)*z)) =
        shortcutStep^[k] (9*B (s0 a d c k+inc k*z)-1)
      rw [lowId (idx a) (2^210*d),hiId (s0 a d c k) (inc k)]
      exact compatible_sound (u := M a d) (v := upper (D a d c k)) (h := 234) (k := k) lo z
    · change shortcutStep^[234] (9*B (idx a+(2^210*d)*z)-1) =
        shortcutStep^[k] (B (s0 a d c k+inc k*z))
      rw [hiId (idx a) (2^210*d),lowId (s0 a d c k) (inc k)]
      exact compatible_sound (u := upper (M a d)) (v := D a d c k) (h := 234) (k := k) hi z

private theorem fork {a d : ℕ}
    (zero : OnRay a (3*d)) (one : OnRay (a+d) (3*d))
    (two : OnRay (a+2*d) (3*d)) : OnRay a d := by
  intro z
  let k := z/3
  have rem : z=3*k+z%3 := by dsimp [k]; omega
  have pick : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases pick with p|p|p
  · have x : z=3*k := by omega
    have id : a+d*z=a+(3*d)*k := by rw [x]; ring
    rw [id]; exact zero k
  · have x : z=3*k+1 := by omega
    have id : a+d*z=(a+d)+(3*d)*k := by rw [x]; ring
    rw [id]; exact one k
  · have x : z=3*k+2 := by omega
    have id : a+d*z=(a+2*d)+(3*d)*k := by rw [x]; ring
    rw [id]; exact two k

set_option maxHeartbeats 0
set_option maxRecDepth 16384

private theorem branch4 : OnRay 4 27 :=
  (fork (fork (leaf 4 243 165890 239 true (by decide +kernel)) (fork (fork (fork (leaf 85 6561 6808309 242 true (by decide +kernel)) (fork (leaf 2272 19683 7179158 245 true (by decide +kernel)) (leaf 8833 19683 7582786 248 true (by decide +kernel)) (fork (fork (leaf 15394 177147 4766387 249 true (by decide +kernel)) (leaf 74443 177147 1296108968 249 false (by decide +kernel)) (leaf 133492 177147 273772271 245 true (by decide +kernel))) (leaf 35077 59049 14233657 246 true (by decide +kernel)) (leaf 54760 59049 257692937 249 true (by decide +kernel)))) (leaf 4459 6561 108464926 246 true (by decide +kernel))) (leaf 814 2187 3001471 242 true (by decide +kernel)) (fork (leaf 1543 6561 388397 239 true (by decide +kernel)) (leaf 3730 6561 47866801 246 true (by decide +kernel)) (leaf 5917 6561 3582289 244 true (by decide +kernel)))) (leaf 328 729 79937 235 true (by decide +kernel)) (fork (fork (fork (leaf 571 19683 55718413 248 true (by decide +kernel)) (fork (leaf 7132 59049 5719112 247 true (by decide +kernel)) (leaf 26815 59049 38266153 248 true (by decide +kernel)) (fork (leaf 46498 177147 1806314431 246 true (by decide +kernel)) (leaf 105547 177147 325784375 247 true (by decide +kernel)) (leaf 164596 177147 34569844 242 true (by decide +kernel)))) (fork (leaf 13693 59049 435022945 248 true (by decide +kernel)) (fork (leaf 33376 177147 101737909 250 true (by decide +kernel)) (fork (leaf 92425 531441 3889022671 250 true (by decide +kernel)) (leaf 269572 531441 36872300 245 true (by decide +kernel)) (leaf 446719 531441 80883058 252 true (by decide +kernel))) (leaf 151474 177147 12295054 244 true (by decide +kernel))) (fork (leaf 53059 177147 90200153 251 true (by decide +kernel)) (leaf 112108 177147 1427380756 248 true (by decide +kernel)) (leaf 171157 177147 1903068779 249 true (by decide +kernel))))) (leaf 2758 6561 1267420 246 true (by decide +kernel)) (leaf 4945 6561 953012 245 true (by decide +kernel))) (leaf 1300 2187 3220399 238 true (by decide +kernel)) (fork (leaf 2029 6561 3585691 244 true (by decide +kernel)) (leaf 4216 6561 69587 241 true (by decide +kernel)) (fork (leaf 6403 19683 55715497 248 true (by decide +kernel)) (leaf 12964 19683 323775251 247 true (by decide +kernel)) (leaf 19525 19683 5025211 248 true (by decide +kernel)))))) (fork (leaf 166 729 245918 239 true (by decide +kernel)) (leaf 409 729 9912229 242 true (by decide +kernel)) (fork (fork (leaf 652 6561 79298318 245 true (by decide +kernel)) (fork (leaf 2839 19683 16900216 248 true (by decide +kernel)) (leaf 9400 19683 431903149 248 true (by decide +kernel)) (fork (leaf 15961 59049 384164393 249 true (by decide +kernel)) (leaf 35644 59049 2051965757 245 true (by decide +kernel)) (leaf 55327 59049 8594450 247 true (by decide +kernel)))) (leaf 5026 6561 160851433 246 true (by decide +kernel))) (leaf 1381 2187 53963381 245 true (by decide +kernel)) (leaf 2110 2187 1010159 241 true (by decide +kernel))))) (fork (leaf 31 243 666287 241 true (by decide +kernel)) (fork (fork (leaf 112 2187 11749708 244 true (by decide +kernel)) (leaf 841 2187 50144 243 true (by decide +kernel)) (fork (fork (fork (leaf 1570 59049 113875061 249 true (by decide +kernel)) (fork (fork (leaf 21253 531441 13824635327 253 true (by decide +kernel)) (leaf 198400 531441 4109185259 253 true (by decide +kernel)) (leaf 375547 531441 1828594781 253 true (by decide +kernel))) (leaf 80302 177147 162784444 246 true (by decide +kernel)) (leaf 139351 177147 91419202 244 true (by decide +kernel))) (leaf 40936 59049 1285070 243 true (by decide +kernel))) (leaf 8131 19683 6809875 242 true (by decide +kernel)) (leaf 14692 19683 963485909 241 true (by decide +kernel))) (fork (leaf 3757 19683 12711977 247 true (by decide +kernel)) (leaf 10318 19683 545155150 246 true (by decide +kernel)) (leaf 16879 19683 237870715 246 true (by decide +kernel))) (leaf 5944 6561 356777905 246 true (by decide +kernel)))) (fork (leaf 355 2187 17584 236 true (by decide +kernel)) (leaf 1084 2187 10673147 245 true (by decide +kernel)) (leaf 1813 2187 706330 244 true (by decide +kernel))) (fork (leaf 598 2187 35972120 245 true (by decide +kernel)) (leaf 1327 2187 19822325 243 true (by decide +kernel)) (fork (leaf 2056 6561 9050621 243 true (by decide +kernel)) (fork (fork (leaf 4243 59049 590408 247 true (by decide +kernel)) (fork (leaf 23926 177147 976453783 248 true (by decide +kernel)) (leaf 82975 177147 86172010 248 true (by decide +kernel)) (leaf 142024 177147 2317829402 251 true (by decide +kernel))) (fork (fork (leaf 43609 531441 768325249 250 true (by decide +kernel)) (leaf 220756 531441 102075382 250 true (by decide +kernel)) (leaf 397903 531441 240343865 253 true (by decide +kernel))) (leaf 102658 177147 2932111 250 true (by decide +kernel)) (leaf 161707 177147 30271798 250 true (by decide +kernel)))) (leaf 10804 19683 5045245 248 true (by decide +kernel)) (leaf 17365 19683 192256819 248 true (by decide +kernel))) (leaf 6430 6561 305365879 244 true (by decide +kernel))))) (leaf 193 243 4543 236 true (by decide +kernel))) (fork (leaf 58 243 55621 238 true (by decide +kernel)) (fork (fork (fork (leaf 139 6561 162793462 246 true (by decide +kernel)) (leaf 2326 6561 162480721 246 true (by decide +kernel)) (leaf 4513 6561 4251271 246 true (by decide +kernel))) (fork (leaf 868 6561 158575468 246 true (by decide +kernel)) (fork (leaf 3055 19683 6382138 246 true (by decide +kernel)) (leaf 9616 19683 32232478 246 true (by decide +kernel)) (fork (leaf 16177 59049 113891801 249 true (by decide +kernel)) (leaf 35860 59049 8094205 244 true (by decide +kernel)) (fork (fork (leaf 55543 531441 65020460149 250 true (by decide +kernel)) (leaf 232690 531441 17485790879 251 true (by decide +kernel)) (leaf 409837 531441 18742385 251 true (by decide +kernel))) (leaf 114592 177147 227586772 250 true (by decide +kernel)) (leaf 173641 177147 228708703 250 true (by decide +kernel))))) (leaf 5242 6561 17996941 244 true (by decide +kernel))) (leaf 1597 2187 182778032 245 true (by decide +kernel))) (fork (leaf 382 2187 7147109 245 true (by decide +kernel)) (leaf 1111 2187 421355 245 true (by decide +kernel)) (leaf 1840 2187 505903 240 true (by decide +kernel))) (fork (leaf 625 2187 2102915 245 true (by decide +kernel)) (leaf 1354 2187 4407685 242 true (by decide +kernel)) (leaf 2083 2187 1003544 241 true (by decide +kernel)))) (fork (leaf 220 729 13503245 243 true (by decide +kernel)) (leaf 463 729 84943 238 true (by decide +kernel)) (leaf 706 729 747526 240 true (by decide +kernel)))))

private theorem branch13 : OnRay 13 27 :=
  (fork (leaf 13 81 2072 239 true (by decide +kernel)) (leaf 40 81 1904087 239 true (by decide +kernel)) (fork (fork (leaf 67 729 21518453 239 true (by decide +kernel)) (leaf 310 729 317741 237 true (by decide +kernel)) (fork (fork (leaf 553 6561 50946757 242 true (by decide +kernel)) (leaf 2740 6561 2760718 246 true (by decide +kernel)) (fork (leaf 4927 19683 1019851 248 true (by decide +kernel)) (leaf 11488 19683 215274419 247 true (by decide +kernel)) (leaf 18049 19683 518768519 243 true (by decide +kernel)))) (leaf 1282 2187 944417 245 true (by decide +kernel)) (leaf 2011 2187 1576279 244 true (by decide +kernel)))) (fork (fork (leaf 148 2187 23495465 245 true (by decide +kernel)) (fork (leaf 877 6561 93836 245 true (by decide +kernel)) (fork (leaf 3064 19683 1452721858 248 true (by decide +kernel)) (leaf 9625 19683 382127 243 true (by decide +kernel)) (leaf 16186 19683 28644506 247 true (by decide +kernel))) (fork (leaf 5251 19683 62654543 247 true (by decide +kernel)) (fork (leaf 11812 59049 378146 245 true (by decide +kernel)) (leaf 31495 59049 31422406 246 true (by decide +kernel)) (leaf 51178 59049 22662788 249 true (by decide +kernel))) (leaf 18373 19683 9482422 246 true (by decide +kernel)))) (leaf 1606 2187 2381176 244 true (by decide +kernel))) (fork (fork (fork (leaf 391 19683 85348465 248 true (by decide +kernel)) (leaf 6952 19683 602010668 245 true (by decide +kernel)) (leaf 13513 19683 36196589 245 true (by decide +kernel))) (fork (leaf 2578 19683 288859750 248 true (by decide +kernel)) (leaf 9139 19683 8433467 247 true (by decide +kernel)) (leaf 15700 19683 38111452 248 true (by decide +kernel))) (fork (leaf 4765 19683 1635362450 247 true (by decide +kernel)) (fork (leaf 11326 59049 7585306 248 true (by decide +kernel)) (leaf 31009 59049 724525064 247 true (by decide +kernel)) (leaf 50692 59049 518806589 243 true (by decide +kernel))) (leaf 17887 19683 85812109 248 true (by decide +kernel)))) (leaf 1120 2187 11262293 241 true (by decide +kernel)) (leaf 1849 2187 44974 244 true (by decide +kernel))) (leaf 634 729 86514533 241 true (by decide +kernel))) (fork (fork (leaf 229 2187 10662554 245 true (by decide +kernel)) (leaf 958 2187 21970 244 true (by decide +kernel)) (fork (fork (leaf 1687 19683 862807 246 true (by decide +kernel)) (leaf 8248 19683 85850827 248 true (by decide +kernel)) (leaf 14809 19683 4304657 239 true (by decide +kernel))) (fork (fork (leaf 3874 59049 729115253 247 true (by decide +kernel)) (leaf 23557 59049 258681301 242 true (by decide +kernel)) (leaf 43240 59049 190901185 248 true (by decide +kernel))) (leaf 10435 19683 216051614 247 true (by decide +kernel)) (leaf 16996 19683 38134861 248 true (by decide +kernel))) (leaf 6061 6561 178344947 245 true (by decide +kernel)))) (leaf 472 729 65677 240 true (by decide +kernel)) (fork (fork (fork (fork (leaf 715 59049 8568980 247 true (by decide +kernel)) (leaf 20398 59049 63701063 247 true (by decide +kernel)) (fork (leaf 40081 177147 96335477 247 true (by decide +kernel)) (fork (leaf 99130 531441 965261501 241 true (by decide +kernel)) (leaf 276277 531441 610530781 252 true (by decide +kernel)) (leaf 453424 531441 45857341 250 true (by decide +kernel))) (fork (leaf 158179 531441 241911044 253 true (by decide +kernel)) (leaf 335326 531441 80743153 252 true (by decide +kernel)) (leaf 512473 531441 714460409 247 true (by decide +kernel))))) (leaf 7276 19683 926341 242 false (by decide +kernel)) (leaf 13837 19683 483624746 247 true (by decide +kernel))) (leaf 2902 6561 31915048 246 true (by decide +kernel)) (leaf 5089 6561 10680293 245 true (by decide +kernel))) (leaf 1444 2187 24532 236 true (by decide +kernel)) (leaf 2173 2187 892807 242 true (by decide +kernel))))))

private theorem branch7 : OnRay 7 27 :=
  (fork (leaf 7 81 2069 239 true (by decide +kernel)) (leaf 34 81 16249 238 true (by decide +kernel)) (leaf 61 81 18749 237 true (by decide +kernel)))

private theorem branch16 : OnRay 16 27 :=
  (fork (leaf 16 81 559151 239 true (by decide +kernel)) (leaf 43 81 1972 236 true (by decide +kernel)) (fork (fork (fork (fork (leaf 70 6561 1439023 238 true (by decide +kernel)) (leaf 2257 6561 233917 240 true (by decide +kernel)) (fork (leaf 4444 19683 9073127 243 true (by decide +kernel)) (leaf 11005 19683 25196932 248 true (by decide +kernel)) (leaf 17566 19683 535148638 246 true (by decide +kernel)))) (fork (leaf 799 6561 36090575 245 true (by decide +kernel)) (fork (leaf 2986 19683 37926001 248 true (by decide +kernel)) (fork (fork (leaf 9547 177147 17048899 248 true (by decide +kernel)) (leaf 68596 177147 13180321291 250 true (by decide +kernel)) (leaf 127645 177147 13178077429 250 true (by decide +kernel))) (fork (fork (leaf 29230 531441 343974109 250 true (by decide +kernel)) (leaf 206377 531441 2047283566 252 true (by decide +kernel)) (leaf 383524 531441 15630029791 252 true (by decide +kernel))) (leaf 88279 177147 21479929 246 true (by decide +kernel)) (leaf 147328 177147 227175187 250 true (by decide +kernel))) (leaf 48913 59049 289894645 248 true (by decide +kernel))) (leaf 16108 19683 311255 245 true (by decide +kernel))) (fork (leaf 5173 19683 143137580 247 true (by decide +kernel)) (leaf 11734 19683 55715059 248 true (by decide +kernel)) (leaf 18295 19683 270271 236 true (by decide +kernel)))) (fork (leaf 1528 6561 105715150 246 true (by decide +kernel)) (leaf 3715 6561 6337870 246 true (by decide +kernel)) (leaf 5902 6561 481126 244 true (by decide +kernel)))) (fork (fork (fork (fork (leaf 313 59049 321788264 247 true (by decide +kernel)) (leaf 19996 59049 57003445 248 true (by decide +kernel)) (leaf 39679 59049 433342405 248 true (by decide +kernel))) (leaf 6874 19683 127120852 248 true (by decide +kernel)) (leaf 13435 19683 6035141 243 true (by decide +kernel))) (leaf 2500 6561 1260628 246 true (by decide +kernel)) (leaf 4687 6561 24037775 245 true (by decide +kernel))) (leaf 1042 2187 26870440 244 true (by decide +kernel)) (fork (leaf 1771 6561 66559 238 true (by decide +kernel)) (leaf 3958 6561 1255525 246 true (by decide +kernel)) (fork (leaf 6145 19683 128075842 248 true (by decide +kernel)) (leaf 12706 19683 1095187 244 true (by decide +kernel)) (leaf 19267 19683 228196 248 true (by decide +kernel))))) (fork (leaf 556 2187 948163 238 true (by decide +kernel)) (leaf 1285 2187 283067 245 true (by decide +kernel)) (leaf 2014 2187 47779 240 true (by decide +kernel)))) (fork (leaf 151 729 1306324 242 true (by decide +kernel)) (fork (leaf 394 2187 33962851 242 true (by decide +kernel)) (leaf 1123 2187 9033437 243 true (by decide +kernel)) (leaf 1852 2187 10737575 245 true (by decide +kernel))) (leaf 637 729 177589 242 true (by decide +kernel))) (fork (fork (fork (fork (leaf 232 19683 7171226 245 true (by decide +kernel)) (leaf 6793 19683 4529557 242 true (by decide +kernel)) (fork (leaf 13354 59049 1604040053 247 true (by decide +kernel)) (fork (leaf 33037 177147 4815649765 248 true (by decide +kernel)) (fork (leaf 92086 531441 362115158 253 true (by decide +kernel)) (leaf 269233 531441 137541550 244 true (by decide +kernel)) (leaf 446380 531441 54397474 252 true (by decide +kernel))) (leaf 151135 177147 30398809 250 true (by decide +kernel))) (leaf 52720 59049 386273162 249 true (by decide +kernel)))) (fork (fork (fork (fork (leaf 2419 531441 54854387 245 true (by decide +kernel)) (leaf 179566 531441 256769957 249 true (by decide +kernel)) (leaf 356713 531441 46048981 250 true (by decide +kernel))) (leaf 61468 177147 144248171 247 true (by decide +kernel)) (leaf 120517 177147 33800933 249 true (by decide +kernel))) (leaf 22102 59049 4325992 246 true (by decide +kernel)) (leaf 41785 59049 429958063 248 true (by decide +kernel))) (leaf 8980 19683 21456763 246 true (by decide +kernel)) (leaf 15541 19683 16105121 245 true (by decide +kernel))) (leaf 4606 6561 9445759 246 true (by decide +kernel))) (leaf 961 2187 2613296 243 true (by decide +kernel)) (leaf 1690 2187 1790255 243 true (by decide +kernel))) (fork (leaf 475 2187 1776161 243 true (by decide +kernel)) (fork (leaf 1204 6561 107688958 246 true (by decide +kernel)) (leaf 3391 6561 411974477 245 true (by decide +kernel)) (leaf 5578 6561 1260790 246 true (by decide +kernel))) (fork (leaf 1933 6561 360668725 246 true (by decide +kernel)) (fork (leaf 4120 19683 25494526 248 true (by decide +kernel)) (fork (leaf 10681 59049 544857865 246 true (by decide +kernel)) (fork (leaf 30364 177147 1691741209 250 true (by decide +kernel)) (fork (leaf 89413 531441 13821911645 253 true (by decide +kernel)) (leaf 266560 531441 129506059 248 true (by decide +kernel)) (leaf 443707 531441 162889567 246 true (by decide +kernel))) (leaf 148462 177147 151920436 250 false (by decide +kernel))) (fork (leaf 50047 177147 3391847 245 true (by decide +kernel)) (leaf 109096 177147 1301856824 249 true (by decide +kernel)) (leaf 168145 177147 114558581 249 true (by decide +kernel)))) (leaf 17242 19683 48045823 246 true (by decide +kernel))) (leaf 6307 6561 8045878 244 true (by decide +kernel)))) (fork (leaf 718 2187 266851 242 true (by decide +kernel)) (leaf 1447 2187 121141871 245 true (by decide +kernel)) (leaf 2176 2187 102011231 243 true (by decide +kernel))))))

private theorem branch25 : OnRay 25 27 :=
  (fork (fork (leaf 25 243 7433096 241 true (by decide +kernel)) (fork (fork (leaf 106 2187 42899 241 true (by decide +kernel)) (fork (leaf 835 6561 9535381 246 true (by decide +kernel)) (leaf 3022 6561 270528650 245 true (by decide +kernel)) (leaf 5209 6561 453326 241 true (by decide +kernel))) (leaf 1564 2187 40688239 244 true (by decide +kernel))) (leaf 349 729 1773695 243 true (by decide +kernel)) (fork (leaf 592 2187 238907 243 true (by decide +kernel)) (leaf 1321 2187 1593913 244 true (by decide +kernel)) (leaf 2050 2187 58063 238 true (by decide +kernel)))) (fork (fork (leaf 187 2187 398863 242 true (by decide +kernel)) (fork (fork (leaf 916 19683 12611984 247 true (by decide +kernel)) (fork (leaf 7477 59049 3287805877 248 true (by decide +kernel)) (leaf 27160 59049 5114503 248 true (by decide +kernel)) (leaf 46843 59049 17063753 241 true (by decide +kernel))) (leaf 14038 19683 12080659 244 true (by decide +kernel))) (leaf 3103 6561 3010870 242 true (by decide +kernel)) (fork (leaf 5290 19683 5027023 248 true (by decide +kernel)) (leaf 11851 19683 120774230 245 true (by decide +kernel)) (leaf 18412 19683 85799494 248 true (by decide +kernel)))) (leaf 1645 2187 628469 245 true (by decide +kernel))) (leaf 430 729 4498273 242 true (by decide +kernel)) (leaf 673 729 6744565 242 true (by decide +kernel)))) (fork (leaf 52 243 1801018 236 true (by decide +kernel)) (fork (leaf 133 729 1191683 243 true (by decide +kernel)) (leaf 376 729 59477 241 true (by decide +kernel)) (fork (leaf 619 2187 60375802 244 true (by decide +kernel)) (fork (leaf 1348 6561 568708 246 true (by decide +kernel)) (fork (leaf 3535 19683 16783390 248 true (by decide +kernel)) (leaf 10096 19683 590578 246 true (by decide +kernel)) (leaf 16657 19683 729189716 247 true (by decide +kernel))) (leaf 5722 6561 4227559 246 true (by decide +kernel))) (leaf 2077 2187 7172675 245 true (by decide +kernel)))) (fork (fork (fork (leaf 214 6561 364192045 246 true (by decide +kernel)) (leaf 2401 6561 5432879 237 true (by decide +kernel)) (leaf 4588 6561 60712681 244 true (by decide +kernel))) (leaf 943 2187 35882315 245 true (by decide +kernel)) (leaf 1672 2187 309199 244 true (by decide +kernel))) (leaf 457 729 9603629 239 true (by decide +kernel)) (leaf 700 729 12163 238 true (by decide +kernel)))) (leaf 79 81 281434 238 true (by decide +kernel)))

private theorem branch11 : OnRay 11 27 :=
  (fork (fork (leaf 11 243 666895 241 true (by decide +kernel)) (fork (fork (fork (leaf 92 6561 5368775 244 true (by decide +kernel)) (fork (leaf 2279 19683 6314816 246 true (by decide +kernel)) (leaf 8840 19683 5031701 248 true (by decide +kernel)) (leaf 15401 19683 8614847 240 true (by decide +kernel))) (fork (leaf 4466 19683 143545639 247 true (by decide +kernel)) (leaf 11027 19683 38186621 248 true (by decide +kernel)) (fork (leaf 17588 59049 1037995817 244 true (by decide +kernel)) (fork (leaf 37271 177147 1029053170 251 true (by decide +kernel)) (leaf 96320 177147 162652511 246 true (by decide +kernel)) (leaf 155369 177147 101892173 250 true (by decide +kernel))) (leaf 56954 59049 3273319 245 true (by decide +kernel))))) (fork (leaf 821 6561 1698095 240 true (by decide +kernel)) (leaf 3008 6561 4036318 243 true (by decide +kernel)) (fork (leaf 5195 19683 428956136 248 true (by decide +kernel)) (fork (leaf 11756 59049 6140212 243 true (by decide +kernel)) (leaf 31439 59049 43130992 247 true (by decide +kernel)) (leaf 51122 59049 1845608789 246 true (by decide +kernel))) (leaf 18317 19683 161911847 246 true (by decide +kernel)))) (leaf 1550 2187 532015 243 true (by decide +kernel))) (leaf 335 729 1001182 241 true (by decide +kernel)) (fork (fork (fork (fork (leaf 578 59049 647456147 248 true (by decide +kernel)) (fork (leaf 20261 177147 8989628 250 true (by decide +kernel)) (leaf 79310 177147 3900968267 250 true (by decide +kernel)) (leaf 138359 177147 1543096828 251 true (by decide +kernel))) (fork (fork (leaf 39944 531441 404089661 252 true (by decide +kernel)) (leaf 217091 531441 360528853 253 true (by decide +kernel)) (leaf 394238 531441 9835997 250 true (by decide +kernel))) (leaf 98993 177147 1127738 246 true (by decide +kernel)) (leaf 158042 177147 85880474 248 true (by decide +kernel)))) (leaf 7139 19683 5048954 248 true (by decide +kernel)) (leaf 13700 19683 9029482 243 true (by decide +kernel))) (leaf 2765 6561 9488639 246 true (by decide +kernel)) (leaf 4952 6561 70488443 246 true (by decide +kernel))) (leaf 1307 2187 3187373 238 true (by decide +kernel)) (leaf 2036 2187 114823 239 true (by decide +kernel)))) (fork (fork (fork (leaf 173 6561 40694495 244 true (by decide +kernel)) (leaf 2360 6561 4767445 245 true (by decide +kernel)) (leaf 4547 6561 47899 245 true (by decide +kernel))) (leaf 902 2187 2381171 244 false (by decide +kernel)) (leaf 1631 2187 1415503 245 true (by decide +kernel))) (fork (fork (leaf 416 6561 72022097 246 true (by decide +kernel)) (leaf 2603 6561 2271262 241 true (by decide +kernel)) (leaf 4790 6561 4225097 246 true (by decide +kernel))) (leaf 1145 2187 20345182 243 true (by decide +kernel)) (leaf 1874 2187 10444654 245 true (by decide +kernel))) (fork (leaf 659 2187 506018 240 true (by decide +kernel)) (leaf 1388 2187 202117 241 true (by decide +kernel)) (leaf 2117 2187 1188277 243 true (by decide +kernel))))) (fork (leaf 38 243 2250823 241 true (by decide +kernel)) (leaf 119 243 5372431 237 true (by decide +kernel)) (fork (fork (fork (fork (leaf 200 19683 3366611 248 true (by decide +kernel)) (leaf 6761 19683 32178629 246 true (by decide +kernel)) (leaf 13322 19683 1458307727 248 true (by decide +kernel))) (leaf 2387 6561 4244078 246 true (by decide +kernel)) (leaf 4574 6561 362778671 246 true (by decide +kernel))) (leaf 929 2187 179324 242 true (by decide +kernel)) (leaf 1658 2187 35872552 245 false (by decide +kernel))) (leaf 443 729 22620374 242 true (by decide +kernel)) (leaf 686 729 980014 241 true (by decide +kernel)))) (leaf 65 81 5018 238 true (by decide +kernel)))

private theorem branch20 : OnRay 20 27 :=
  (fork (fork (leaf 20 243 265711 235 true (by decide +kernel)) (fork (fork (leaf 101 2187 135391 241 true (by decide +kernel)) (leaf 830 2187 23985226 245 true (by decide +kernel)) (leaf 1559 2187 1337309 242 true (by decide +kernel))) (fork (fork (leaf 344 6561 4765627 245 true (by decide +kernel)) (leaf 2531 6561 6357917 246 true (by decide +kernel)) (leaf 4718 6561 591056 242 true (by decide +kernel))) (fork (fork (leaf 1073 19683 6993451 245 true (by decide +kernel)) (leaf 7634 19683 25445519 248 true (by decide +kernel)) (leaf 14195 19683 288042983 248 true (by decide +kernel))) (leaf 3260 6561 80612245 245 true (by decide +kernel)) (leaf 5447 6561 20319820 243 true (by decide +kernel))) (leaf 1802 2187 6964291 245 true (by decide +kernel))) (fork (leaf 587 2187 239272 243 true (by decide +kernel)) (fork (fork (fork (leaf 1316 59049 971485829 248 true (by decide +kernel)) (leaf 20999 59049 72401915 246 true (by decide +kernel)) (leaf 40682 59049 85376852 248 true (by decide +kernel))) (leaf 7877 19683 4246247 246 true (by decide +kernel)) (leaf 14438 19683 83559455 248 true (by decide +kernel))) (leaf 3503 6561 122482 239 true (by decide +kernel)) (leaf 5690 6561 158571902 246 true (by decide +kernel))) (leaf 2045 2187 15663205 245 true (by decide +kernel)))) (leaf 182 243 979249 241 true (by decide +kernel))) (leaf 47 81 167410 239 true (by decide +kernel)) (leaf 74 81 3797759 240 true (by decide +kernel)))

private theorem branch5 : OnRay 5 27 :=
  (fork (leaf 5 81 2351866 237 true (by decide +kernel)) (fork (leaf 32 243 4538 236 true (by decide +kernel)) (fork (fork (leaf 113 2187 60464987 244 true (by decide +kernel)) (leaf 842 2187 27008990 244 true (by decide +kernel)) (fork (leaf 1571 6561 601943857 245 true (by decide +kernel)) (leaf 3758 6561 40308866 244 true (by decide +kernel)) (leaf 5945 6561 10128611 242 true (by decide +kernel)))) (leaf 356 729 6006487 243 true (by decide +kernel)) (leaf 599 729 1332983 242 true (by decide +kernel))) (leaf 194 243 5045149 241 true (by decide +kernel))) (fork (fork (fork (fork (fork (leaf 59 19683 16896719 248 true (by decide +kernel)) (fork (fork (leaf 6620 177147 90132487 251 true (by decide +kernel)) (leaf 65669 177147 144933562 247 true (by decide +kernel)) (fork (leaf 124718 531441 13888065358 253 true (by decide +kernel)) (leaf 301865 531441 6014589796 253 true (by decide +kernel)) (leaf 479012 531441 235523215 253 true (by decide +kernel)))) (leaf 26303 59049 203458 243 true (by decide +kernel)) (leaf 45986 59049 643491902 248 true (by decide +kernel))) (leaf 13181 19683 324022618 247 true (by decide +kernel))) (fork (leaf 2246 19683 3604310 244 true (by decide +kernel)) (leaf 8807 19683 320648077 247 true (by decide +kernel)) (leaf 15368 19683 11230202 248 true (by decide +kernel))) (leaf 4433 6561 428920 245 true (by decide +kernel))) (leaf 788 2187 939949 245 true (by decide +kernel)) (fork (leaf 1517 6561 22651157 242 true (by decide +kernel)) (leaf 3704 6561 81677 236 true (by decide +kernel)) (leaf 5891 6561 1889375 246 true (by decide +kernel)))) (fork (fork (leaf 302 6561 9010264 243 true (by decide +kernel)) (leaf 2489 6561 675739 241 true (by decide +kernel)) (fork (leaf 4676 19683 48053543 246 true (by decide +kernel)) (leaf 11237 19683 449818 245 true (by decide +kernel)) (leaf 17798 19683 128060714 248 true (by decide +kernel)))) (fork (leaf 1031 6561 4222418 246 true (by decide +kernel)) (fork (leaf 3218 19683 42894460 247 true (by decide +kernel)) (leaf 9779 19683 85382138 248 true (by decide +kernel)) (fork (leaf 16340 59049 38169182 248 true (by decide +kernel)) (fork (fork (leaf 36023 531441 5889062 248 true (by decide +kernel)) (leaf 213170 531441 9184506085 253 true (by decide +kernel)) (leaf 390317 531441 58838481709 251 true (by decide +kernel))) (leaf 95072 177147 57143594 248 true (by decide +kernel)) (leaf 154121 177147 135745045 251 true (by decide +kernel))) (leaf 55706 59049 22564408 249 true (by decide +kernel)))) (leaf 5405 6561 2119957 245 true (by decide +kernel))) (leaf 1760 2187 357034 243 true (by decide +kernel))) (fork (leaf 545 2187 4689439 245 true (by decide +kernel)) (fork (leaf 1274 6561 4198604 246 true (by decide +kernel)) (leaf 3461 6561 34376879 242 true (by decide +kernel)) (leaf 5648 6561 30389404 243 true (by decide +kernel))) (leaf 2003 2187 60768602 244 true (by decide +kernel)))) (leaf 140 243 5379511 237 true (by decide +kernel)) (fork (fork (fork (leaf 221 6561 21334154 246 true (by decide +kernel)) (leaf 2408 6561 4027630 243 true (by decide +kernel)) (leaf 4595 6561 4220879 246 true (by decide +kernel))) (fork (leaf 950 6561 107690765 246 true (by decide +kernel)) (fork (leaf 3137 19683 1143010 247 true (by decide +kernel)) (leaf 9698 19683 127988219 248 true (by decide +kernel)) (leaf 16259 19683 219950 238 true (by decide +kernel))) (fork (leaf 5324 19683 12406060 247 true (by decide +kernel)) (fork (leaf 11885 59049 1944381991 249 true (by decide +kernel)) (leaf 31568 59049 96130981 247 true (by decide +kernel)) (leaf 51251 59049 969897926 248 true (by decide +kernel))) (leaf 18446 19683 26748278 244 true (by decide +kernel)))) (fork (fork (leaf 1679 19683 64434061 247 true (by decide +kernel)) (fork (leaf 8240 59049 1458146405 248 true (by decide +kernel)) (leaf 27923 59049 576043159 249 true (by decide +kernel)) (fork (leaf 47606 177147 40568587 251 true (by decide +kernel)) (leaf 106655 177147 17153975 248 true (by decide +kernel)) (leaf 165704 177147 2302794826 251 true (by decide +kernel)))) (leaf 14801 19683 2186955407 248 true (by decide +kernel))) (leaf 3866 6561 3584303 244 true (by decide +kernel)) (leaf 6053 6561 15958159 245 true (by decide +kernel)))) (leaf 464 729 22061 236 true (by decide +kernel)) (leaf 707 729 44852 240 true (by decide +kernel)))))

private theorem branch14 : OnRay 14 27 :=
  (fork (fork (fork (fork (fork (fork (leaf 14 19683 8491078 247 true (by decide +kernel)) (fork (fork (fork (leaf 6575 531441 686974687 251 true (by decide +kernel)) (leaf 183722 531441 2739749986 253 true (by decide +kernel)) (leaf 360869 531441 35153225069 252 true (by decide +kernel))) (fork (leaf 65624 531441 4631741753 252 true (by decide +kernel)) (leaf 242771 531441 773747882 250 true (by decide +kernel)) (leaf 419918 531441 1737427562 250 true (by decide +kernel))) (leaf 124673 177147 86056364 248 true (by decide +kernel))) (leaf 26258 59049 170675869 249 true (by decide +kernel)) (fork (leaf 45941 177147 1294771999 249 true (by decide +kernel)) (leaf 104990 177147 2255040565 251 false (by decide +kernel)) (leaf 164039 177147 289932878 248 true (by decide +kernel)))) (leaf 13136 19683 2475682957 247 true (by decide +kernel))) (fork (leaf 2201 19683 25159349 248 true (by decide +kernel)) (leaf 8762 19683 1086703948 247 true (by decide +kernel)) (fork (fork (leaf 15323 177147 2314802527 251 true (by decide +kernel)) (leaf 74372 177147 40844555 244 true (by decide +kernel)) (fork (leaf 133421 531441 594845933 252 true (by decide +kernel)) (leaf 310568 531441 68812933 243 true (by decide +kernel)) (leaf 487715 531441 729352522 247 true (by decide +kernel)))) (leaf 35006 59049 19150516 247 true (by decide +kernel)) (leaf 54689 59049 192910997 248 true (by decide +kernel)))) (fork (leaf 4388 19683 2879395 239 true (by decide +kernel)) (leaf 10949 19683 37929242 248 true (by decide +kernel)) (leaf 17510 19683 5371415 244 true (by decide +kernel)))) (fork (fork (leaf 743 19683 694109 248 true (by decide +kernel)) (leaf 7304 19683 8042471 244 true (by decide +kernel)) (fork (leaf 13865 59049 3278576270 248 true (by decide +kernel)) (fork (leaf 33548 177147 324306271 247 true (by decide +kernel)) (fork (leaf 92597 531441 607671230 252 true (by decide +kernel)) (leaf 269744 531441 908112542 252 true (by decide +kernel)) (leaf 446891 531441 48395237 246 true (by decide +kernel))) (leaf 151646 177147 19318186 247 true (by decide +kernel))) (leaf 53231 59049 9619727 246 true (by decide +kernel)))) (fork (leaf 2930 19683 2878666 239 true (by decide +kernel)) (leaf 9491 19683 2264375 248 true (by decide +kernel)) (fork (leaf 16052 59049 37995581 248 true (by decide +kernel)) (leaf 35735 59049 15151009 249 true (by decide +kernel)) (fork (leaf 55418 177147 576273973 249 true (by decide +kernel)) (leaf 114467 177147 11713668307 251 true (by decide +kernel)) (leaf 173516 177147 5207177095 251 true (by decide +kernel))))) (fork (leaf 5117 19683 84836747 248 true (by decide +kernel)) (leaf 11678 19683 60351137 244 true (by decide +kernel)) (leaf 18239 19683 2235223 241 true (by decide +kernel)))) (leaf 1472 2187 23725591 245 true (by decide +kernel))) (leaf 257 729 527989 243 true (by decide +kernel)) (fork (fork (fork (leaf 500 19683 120143 248 true (by decide +kernel)) (leaf 7061 19683 1697041 247 true (by decide +kernel)) (leaf 13622 19683 144687475 247 true (by decide +kernel))) (fork (fork (fork (leaf 2687 177147 227913263 250 true (by decide +kernel)) (leaf 61736 177147 3455574775 251 true (by decide +kernel)) (leaf 120785 177147 771872651 250 true (by decide +kernel))) (fork (leaf 22370 177147 19728569951 250 true (by decide +kernel)) (leaf 81419 177147 81225709 245 true (by decide +kernel)) (leaf 140468 177147 614910571 245 true (by decide +kernel))) (leaf 42053 59049 50882458 249 true (by decide +kernel))) (leaf 9248 19683 324010540 247 true (by decide +kernel)) (leaf 15809 19683 214487767 247 true (by decide +kernel))) (fork (leaf 4874 19683 39673538 244 true (by decide +kernel)) (leaf 11435 19683 542893190 246 true (by decide +kernel)) (fork (leaf 17996 59049 3765943 247 false (by decide +kernel)) (fork (leaf 37679 177147 3874709519 250 true (by decide +kernel)) (leaf 96728 177147 4530335 246 true (by decide +kernel)) (leaf 155777 177147 20286044 250 true (by decide +kernel))) (leaf 57362 59049 81046375 245 true (by decide +kernel))))) (fork (leaf 1229 6561 12059018 244 true (by decide +kernel)) (leaf 3416 6561 36115918 245 true (by decide +kernel)) (leaf 5603 6561 21511 235 true (by decide +kernel))) (leaf 1958 2187 23986087 245 true (by decide +kernel)))) (fork (leaf 95 729 1787134 243 true (by decide +kernel)) (leaf 338 729 2001161 242 true (by decide +kernel)) (fork (fork (fork (leaf 581 19683 287932583 248 true (by decide +kernel)) (fork (leaf 7142 59049 375958057 249 true (by decide +kernel)) (leaf 26825 59049 4609766 242 true (by decide +kernel)) (leaf 46508 59049 22097083 249 true (by decide +kernel))) (leaf 13703 19683 2266643 248 true (by decide +kernel))) (leaf 2768 6561 3011069 242 true (by decide +kernel)) (leaf 4955 6561 14265482 246 true (by decide +kernel))) (leaf 1310 2187 1397375 238 true (by decide +kernel)) (fork (leaf 2039 6561 10451149 245 true (by decide +kernel)) (leaf 4226 6561 804685 243 true (by decide +kernel)) (leaf 6413 6561 17882837 244 true (by decide +kernel))))) (fork (fork (leaf 176 2187 179471 242 true (by decide +kernel)) (fork (fork (leaf 905 19683 1024265 248 true (by decide +kernel)) (leaf 7466 19683 433997777 248 true (by decide +kernel)) (leaf 14027 19683 9671569 239 true (by decide +kernel))) (leaf 3092 6561 3789194 240 true (by decide +kernel)) (fork (leaf 5279 19683 2150188 245 true (by decide +kernel)) (fork (leaf 11840 59049 128554796 248 true (by decide +kernel)) (leaf 31523 59049 2408384917 247 true (by decide +kernel)) (fork (fork (leaf 51206 531441 446353009 251 true (by decide +kernel)) (leaf 228353 531441 407146091 252 true (by decide +kernel)) (leaf 405500 531441 10317635006 252 true (by decide +kernel))) (leaf 110255 177147 32414261 246 true (by decide +kernel)) (leaf 169304 177147 575993875 249 true (by decide +kernel)))) (leaf 18401 19683 28487143 247 true (by decide +kernel)))) (fork (leaf 1634 6561 2072914 245 true (by decide +kernel)) (fork (leaf 3821 19683 432198605 248 true (by decide +kernel)) (fork (leaf 10382 59049 24845798 248 true (by decide +kernel)) (leaf 30065 59049 1295251519 249 true (by decide +kernel)) (fork (leaf 49748 177147 89899711 251 true (by decide +kernel)) (leaf 108797 177147 1528982890 251 true (by decide +kernel)) (leaf 167846 177147 751795910 250 true (by decide +kernel)))) (fork (leaf 16943 59049 28556398 247 true (by decide +kernel)) (fork (leaf 36626 177147 48310106 246 true (by decide +kernel)) (leaf 95675 177147 971683391 248 true (by decide +kernel)) (leaf 154724 177147 751290713 250 true (by decide +kernel))) (leaf 56309 59049 84905192 248 true (by decide +kernel)))) (leaf 6008 6561 32152550 246 true (by decide +kernel)))) (fork (leaf 419 2187 3556124 244 true (by decide +kernel)) (leaf 1148 2187 7109332 245 true (by decide +kernel)) (leaf 1877 2187 54696347 238 true (by decide +kernel))) (fork (leaf 662 2187 36108709 245 true (by decide +kernel)) (leaf 1391 2187 127456 245 true (by decide +kernel)) (fork (leaf 2120 6561 232160 240 true (by decide +kernel)) (leaf 4307 6561 1233230 246 true (by decide +kernel)) (leaf 6494 6561 107339909 246 true (by decide +kernel)))))) (fork (leaf 41 243 59455 241 true (by decide +kernel)) (leaf 122 243 294598 241 true (by decide +kernel)) (fork (leaf 203 729 150053 240 true (by decide +kernel)) (leaf 446 729 10487 236 true (by decide +kernel)) (fork (leaf 689 2187 81463579 245 true (by decide +kernel)) (fork (leaf 1418 6561 599969 242 true (by decide +kernel)) (fork (leaf 3605 19683 1282343 246 true (by decide +kernel)) (fork (fork (leaf 10166 177147 128331830 248 true (by decide +kernel)) (fork (leaf 69215 531441 1029252796 251 true (by decide +kernel)) (leaf 246362 531441 3086489633 252 true (by decide +kernel)) (leaf 423509 531441 4069294 245 true (by decide +kernel))) (leaf 128264 177147 86111795 248 true (by decide +kernel))) (leaf 29849 59049 1709095 237 true (by decide +kernel)) (leaf 49532 59049 1172244397 243 true (by decide +kernel))) (leaf 16727 19683 289424063 248 true (by decide +kernel))) (leaf 5792 6561 162547349 246 true (by decide +kernel))) (fork (leaf 2147 6561 5094253 241 true (by decide +kernel)) (leaf 4334 6561 162034133 246 true (by decide +kernel)) (fork (leaf 6521 19683 105749501 246 true (by decide +kernel)) (leaf 13082 19683 289297946 248 true (by decide +kernel)) (leaf 19643 19683 286233959 248 true (by decide +kernel))))))) (leaf 68 81 46721 236 true (by decide +kernel)))

private theorem branch23 : OnRay 23 27 :=
  (fork (fork (leaf 23 243 16874 238 true (by decide +kernel)) (fork (fork (leaf 104 2187 65735 244 true (by decide +kernel)) (leaf 833 2187 9546145 239 true (by decide +kernel)) (leaf 1562 2187 182300551 245 true (by decide +kernel))) (fork (fork (leaf 347 6561 45289309 243 true (by decide +kernel)) (fork (leaf 2534 19683 528553 247 true (by decide +kernel)) (leaf 9095 19683 288868493 248 true (by decide +kernel)) (leaf 15656 19683 47761 239 true (by decide +kernel))) (leaf 4721 6561 716975 244 true (by decide +kernel))) (leaf 1076 2187 242075 236 true (by decide +kernel)) (leaf 1805 2187 180155 242 true (by decide +kernel))) (fork (leaf 590 2187 422584 245 true (by decide +kernel)) (leaf 1319 2187 4021834 243 true (by decide +kernel)) (leaf 2048 2187 7965665 244 true (by decide +kernel)))) (fork (leaf 185 729 13417591 243 true (by decide +kernel)) (fork (leaf 428 2187 39646871 244 true (by decide +kernel)) (leaf 1157 2187 2374559 244 true (by decide +kernel)) (fork (leaf 1886 6561 244137821 246 true (by decide +kernel)) (leaf 4073 6561 3191245 245 true (by decide +kernel)) (fork (leaf 6260 19683 677338163 244 true (by decide +kernel)) (leaf 12821 19683 2132737 245 true (by decide +kernel)) (leaf 19382 19683 12677500 247 true (by decide +kernel))))) (leaf 671 729 17765 238 true (by decide +kernel)))) (leaf 50 81 13172 240 true (by decide +kernel)) (leaf 77 81 158213 236 true (by decide +kernel)))

private theorem complete : OnRay 1 1 :=
  (fork (fork (leaf 1 9 2063 235 true (by decide +kernel)) (fork branch4 branch13 (leaf 22 27 35423 235 true (by decide +kernel))) (fork branch7 branch16 branch25)) (fork (fork (leaf 2 27 711511 237 true (by decide +kernel)) branch11 branch20) (fork branch5 branch14 branch23) (leaf 8 9 286 235 true (by decide +kernel))) (leaf 3 3 21 235 false (by decide +kernel)))

theorem ticket {t : ℕ} (addr : 2^210 ∣ t+7) :
    ∃ s k cross, s < t ∧ 235 ≤ k ∧ k ≤ 253 ∧
      1000*old (B s) < 987*old (B t) ∧ Ports t s k cross := by
  obtain ⟨u, hu⟩ := addr
  cases u with
  | zero => simp at hu
  | succ z =>
    have rel : idx (1+1*z) = t := by
      unfold idx
      rw [Nat.mul_succ] at hu
      simp only [one_mul]
      rw [Nat.mul_add, Nat.mul_one]
      omega
    obtain ⟨s,k,cross,ord,low,high,price,ports⟩ := complete z
    rw [rel] at ord price ports
    refine ⟨s,k,cross,ord,low,high,?_,ports⟩
    rw [Row314UnitContacts.price29,Row314UnitContacts.price29]
    calc
      1000*(L*B s) = L*(1000*B s) := by ring
      _ < L*(987*B t) := Nat.mul_lt_mul_of_pos_left price lp
      _ = 987*(L*B t) := by ring

theorem purchase {t : ℕ} (addr : 2^210 ∣ t+7) {P : ℕ → Prop}
    (inv : Row314CriticalTransfer.Inv P) (below : Row314CommonRank.Below old P (B t)) :
    ThreeLowPairRank.Q P (B t) := by
  obtain ⟨s,k,cross,_,_,_,price,lo,hi⟩ := ticket addr
  have cheaper : old (B s)<old (B t) := by omega
  have q := below (B s) (by unfold B; omega) (by unfold B; omega) cheaper
  have labels {x y : ℕ} (join : shortcutStep^[234] x = shortcutStep^[k] y) : P x ↔ P y := by
    rw [OneFamilyChainEndToEnd.label_iterate inv 234 x,OneFamilyChainEndToEnd.label_iterate inv k y,join]
  cases cross
  · exact (labels lo).trans (q.trans (labels hi).symm)
  · exact (labels lo).trans (q.symm.trans (labels hi).symm)

private theorem wide (a d z : ℕ) (aligned : 2^234 ∣ d) (ok : 2 < (run 234 a d).1) :
    2 < shortcutStep^[234] (a+d*z) := by
  rw [run_sound 234 a d z aligned]
  omega

theorem above_two {t : ℕ} (addr : 2^210 ∣ t+7) :
    2 < shortcutStep^[234] (B t) ∧ 2 < shortcutStep^[234] (9*B t-1) := by
  obtain ⟨n,hn⟩ := addr
  cases n with
  | zero => simp at hn
  | succ z =>
    rw [Nat.mul_succ] at hn
    have form : B t = 4890494640379632013010818786939152911301426404372269868349502698893316865426 + 4890494640379632013010818786939152911301426404372269868349502714693495554048*z := by unfold B; omega
    have upper : 9*B t-1 = 44014451763416688117097369082452376201712837639350428815145524290039851788833 + 44014451763416688117097369082452376201712837639350428815145524432241459986432*z := by omega
    rw [upper,form]
    exact ⟨wide _ _ z (by decide +kernel) (by decide +kernel),
           wide _ _ z (by decide +kernel) (by decide +kernel)⟩

private theorem cycle_bound (k : ℕ) : ∀ x : ℕ, (x=1 ∨ x=2) →
    shortcutStep^[k] x=1 ∨ shortcutStep^[k] x=2 := by
  induction k with
  | zero => exact fun _ hx => hx
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply]
    apply ih
    rcases hx with rfl|rfl <;> decide +kernel

def By (H x : ℕ) : Prop := ∃ h ≤ H, shortcutStep^[h] x = 1

private theorem before_deadline {x y k H : ℕ} (later : 234 < k)
    (wideX : 2 < shortcutStep^[234] x)
    (join : shortcutStep^[234] x = shortcutStep^[k] y) (rooted : By H y) :
    ∃ h < H, shortcutStep^[h] x = 1 := by
  obtain ⟨l,deadline,hit⟩ := rooted
  have after : k ≤ l := by
    by_contra! bad
    have eq : k=(k-l)+l := by omega
    have low := cycle_bound (k-l) 1 (Or.inl rfl)
    rw [join,eq,Function.iterate_add_apply,hit] at wideX
    omega
  refine ⟨(l-k)+234,by omega,?_⟩
  rw [Function.iterate_add_apply,join,←Function.iterate_add_apply,
      show l-k+k=l by omega,hit]

theorem earlier_deadline {t : ℕ} (addr : 2^210 ∣ t+7) :
    ∃ s < t, old (B s) < old (B t) ∧ ∀ H : ℕ,
      By H (B s) → By H (9*B s-1) →
      (∃ h < H, shortcutStep^[h] (B t)=1) ∧
      (∃ h < H, shortcutStep^[h] (9*B t-1)=1) := by
  obtain ⟨s,k,cross,ord,loK,hiK,price,lo,hi⟩ := ticket addr
  obtain ⟨wlo,whi⟩ := above_two addr
  refine ⟨s,ord,by omega,?_⟩
  intro H lower upper
  have gt : 234 < k := by omega
  cases cross
  · exact ⟨before_deadline gt wlo lo lower,before_deadline gt whi hi upper⟩
  · exact ⟨before_deadline gt wlo lo upper,before_deadline gt whi hi lower⟩

end CollatzConjecture.Row314Ray29SignedAtlas
