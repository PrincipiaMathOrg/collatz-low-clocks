import Collatz.Community.Ledger.GuardedEvenSReturns

-- BEGIN SUBMISSION BODY
/-! # Period-three descent on the odd M chart

Formalizes the positive fixed-input return in n-d6e17da6ed. The two
ordinary orbit joins lie above 2. The successful arm saves exactly C+17
odd steps, in either orientation, at the landed first-hit rank. The
unbounded suffix clock is obtained by induction on a three-letter word.
This is a class exclusion for the minimum and does not prove Collatz.
-/
namespace CollatzConjecture.OddMPeriodThreeDescent
open Function GuardedEvenSReturns

set_option maxHeartbeats 1300000
set_option maxRecDepth 6000

private theorem repeat_word {D a : ℤ} {t c : ℕ} (h : W D t a = (a,c)) (k : ℕ) :
    W D (t*k) a = (a,c*k) := by
  induction k with
  | zero => simp [W_zero]
  | succ k ih =>
    rw [Nat.mul_succ, W_add, ih]
    simpa only [Nat.mul_succ, h]

private theorem tail (a b z : ℕ) :
    shortcutStep^[a+b] z = shortcutStep^[b] (shortcutStep^[a] z) := by
  rw [Nat.add_comm a b, iterate_add_apply]

private theorem low_seam {x s m : ℕ} (h : 3^11*x+473632 = 2^(33+2*m)*s) :
    shortcutStep^[33+2*m] x = 3^(m+2)*s+2 ∧ odds (33+2*m) x = m+13 := by
  have hz : (177147:ℤ)*x = -473632 + 2^(33+2*m)*s := by
    zify at h
    norm_num only at h
    linarith only [h]
  have w : W 177147 (33+2*m) (-473632) = (354294,m+13) := by
    rw [W_add, show W 177147 33 (-473632) = (354294,13) by decide,
      repeat_word (show W 177147 2 354294 = (354294,1) by decide) m]
    simp only [one_mul, add_comm]
  obtain ⟨he,ho⟩ := run_from (D:=177147) (by decide) hz w
  have pow : (3:ℤ)^(m+13) = 177147*3^(m+2) := by
    calc
      _ = (3:ℤ)^(11+(m+2)) := congrArg ((3:ℤ)^·) (by omega)
      _ = _ := by rw [pow_add]; rfl
  have e : (177147:ℤ)*(shortcutStep^[33+2*m] x : ℕ) = 177147*(3^(m+2)*s+2) := by
    change (177147:ℤ)*(shortcutStep^[33+2*m] x : ℕ) = _ at he
    rw [he,pow]; ring
  exact ⟨by exact_mod_cast mul_left_cancel₀ (by decide : (177147:ℤ) ≠ 0) e, ho⟩

private theorem high_seam {x s m : ℕ} (h : 3^11*x+473632 = 2^(33+2*m)*s) :
    shortcutStep^[33+2*m] (9*x+2)+1 = 3^(16+2*m)*s ∧
      odds (33+2*m) (9*x+2) = 25+2*m := by
  have hz : (177147:ℤ)*(9*x+2 : ℕ) = -3908394 + 2^(33+2*m)*(9*(s:ℤ)) := by
    zify at h
    norm_num only at h
    push_cast
    linear_combination 9*h
  have w : W 177147 (33+2*m) (-3908394) = (-177147,25+2*m) := by
    rw [W_add, show W 177147 33 (-3908394) = (-177147,25) by decide,
      repeat_word (show W 177147 2 (-177147) = (-177147,2) by decide) m]
  obtain ⟨he,ho⟩ := run_from (D:=177147) (by decide) hz w
  have pow : (3:ℤ)^(25+2*m)*9 = 177147*3^(16+2*m) := by
    calc
      _ = (3:ℤ)^(25+2*m+2) := (pow_add (3:ℤ) (25+2*m) 2).symm
      _ = (3:ℤ)^(11+(16+2*m)) := congrArg ((3:ℤ)^·) (by omega)
      _ = _ := by rw [pow_add]; rfl
  have e : (177147:ℤ)*((shortcutStep^[33+2*m] (9*x+2):ℕ)+1) =
      177147*(3^(16+2*m)*s) := by
    change (177147:ℤ)*(shortcutStep^[33+2*m] (9*x+2):ℕ) = _ at he
    linear_combination he + (s:ℤ)*pow
  exact ⟨by exact_mod_cast mul_left_cancel₀ (by decide : (177147:ℤ) ≠ 0) e, ho⟩

private theorem helper_high (m s : ℕ) :
    shortcutStep^[17+2*m] (9*(2^(17+2*m)*3^(m+8)*s)+2) = 1+9*(3^(16+2*m)*s) ∧
    odds (17+2*m) (9*(2^(17+2*m)*3^(m+8)*s)+2) = 8+m := by
  let G := 17+2*m
  let z := 9*(2^G*3^(m+8)*s)+2
  have hz : (1:ℤ)*z = 2 + 2^G*(9*3^(m+8)*(s:ℤ)) := by dsimp [z]; push_cast; ring
  have w : W 1 G 2 = (1,8+m) := by
    dsimp [G]
    rw [W_add, show W 1 17 2 = (1,8) by decide,
      repeat_word (show W 1 2 1 = (1,1) by decide) m]
    simp only [one_mul]
  obtain ⟨he,ho⟩ := run_from (D:=1) (by decide) hz w
  have pow : (3:ℤ)^(8+m)*3^(m+8) = 3^(16+2*m) := by rw [←pow_add]; congr 1; omega
  have e : (shortcutStep^[G] z:ℤ) = 1+9*(3^(16+2*m)*(s:ℤ)) := by
    change (1:ℤ)*(shortcutStep^[G] z:ℤ) = _ at he
    rw [one_mul] at he
    linear_combination he + (9*(s:ℤ))*pow
  exact ⟨by exact_mod_cast e,ho⟩

private theorem high_finish {h : ℕ} (hm : h%8=6) :
    shortcutStep^[3] h = shortcutStep^[3] (9*h+10) ∧ 2 < shortcutStep^[3] h ∧
        odds 3 h = 2 ∧ odds 3 (9*h+10) = 0 := by
  let q := h/8
  have hq : h=6+8*q := by dsimp [q]; omega
  have hz : (1:ℤ)*h = 6+2^3*(q:ℤ) := by exact_mod_cast (show 1*h=6+2^3*q by omega)
  obtain ⟨he,ho⟩ := run_from (D:=1) (by decide) hz (show W 1 3 6 = (8,2) by decide)
  have hq' : 9*h+10 = 2^3*(8+9*q) := by omega
  have hez : (shortcutStep^[3] h:ℤ) = 8+9*(q:ℤ) := by norm_num at he ⊢; omega
  have he' : shortcutStep^[3] h = 8+9*q := by exact_mod_cast hez
  have ht := halve 3 (8+9*q)
  rw [←hq'] at ht
  exact ⟨he'.trans ht.1.symm, by omega, ho, ht.2⟩

private theorem low_period {L B w k : ℕ} (hb : B+1458=729*L)
    (h : 2^(25+3*k)*w=3^(10+2*k)*(6561*L+14329)) :
    shortcutStep^[25+3*k] L+5=w ∧ 9*(shortcutStep^[25+3*k] B+5)=w ∧
      odds (25+3*k) L=18+2*k ∧ odds (25+3*k) B=10+2*k := by
  let R := 25+3*k
  let p := 10+2*k
  have cop : Nat.Coprime (2^R) (3^p) := (show Nat.Coprime 2 3 by decide).pow _ _
  have dvd : 2^R ∣ 6561*L+14329 := cop.dvd_mul_left.mp ⟨w,h.symm⟩
  obtain ⟨v,hv⟩ := dvd
  have hw : w=3^p*v := mul_left_cancel₀ (by positivity : (2:ℕ)^R ≠ 0) (by
    change 2^R*w=3^p*(6561*L+14329) at h
    rw [h,hv]; ring)
  have hvz : (6561:ℤ)*L+14329=2^R*(v:ℤ) := by exact_mod_cast hv
  have hbz : (B:ℤ)+1458=729*L := by exact_mod_cast hb
  have s1 : W 6561 R (-14329) = (-32805,18+2*k) := by
    dsimp [R]
    rw [W_add, show W 6561 25 (-14329) = (-32805,18) by decide,
      repeat_word (show W 6561 3 (-32805) = (-32805,2) by decide) k]
  have s2 : W 9 R (-27451) = (-45,10+2*k) := by
    dsimp [R]
    rw [W_add, show W 9 25 (-27451) = (-45,10) by decide,
      repeat_word (show W 9 3 (-45) = (-45,2) by decide) k]
  obtain ⟨e1,o1⟩ := run_from (D:=6561) (z:=L) (w:=v) (by decide) (by
    change (6561:ℤ)*L = -14329 + 2^R*v
    linarith only [hvz]) s1
  obtain ⟨e2,o2⟩ := run_from (D:=9) (z:=B) (w:=v) (by decide) (by
    change (9:ℤ)*B = -27451 + 2^R*v
    linarith only [hvz,hbz]) s2
  have hwz : (w:ℤ)=3^p*(v:ℤ) := by exact_mod_cast hw
  have pow : (3:ℤ)^(18+2*k)=6561*3^p := by
    calc
      _ = (3:ℤ)^(8+p) := congrArg ((3:ℤ)^·) (by dsimp [p]; omega)
      _ = _ := by rw [pow_add]; rfl
  change (6561:ℤ)*(shortcutStep^[R] L:ℕ) = _ at e1
  rw [pow] at e1
  have c1 : (shortcutStep^[R] L:ℤ)+5=w := by
    apply mul_left_cancel₀ (by decide : (6561:ℤ) ≠ 0)
    linear_combination e1 - (6561:ℤ)*hwz
  change (9:ℤ)*(shortcutStep^[R] B:ℕ) = _ at e2
  have c2 : (9:ℤ)*((shortcutStep^[R] B:ℕ)+5)=w := by linear_combination e2 - hwz
  exact ⟨by exact_mod_cast c1, by exact_mod_cast c2, o1,o2⟩

private theorem low_finish {a b w : ℕ} (wa : a+5=w) (wb : 9*(b+5)=w) (hm : w%32=5) :
    shortcutStep^[5] a = (w-5)/32 ∧ shortcutStep^[5] b = (w-5)/32 ∧
      2 < (w-5)/32 ∧ odds 5 a=0 ∧ odds 5 b=2 := by
  let q := w/32
  have hq : w=5+32*q := by dsimp [q]; omega
  have hqa : a=2^5*q := by omega
  have hqb : (9:ℤ)*(b:ℤ)=-40+2^5*(q:ℤ) := by omega
  have hp : 2<q := by omega
  have he : (w-5)/32=q := by omega
  obtain ⟨sa,oa⟩ := halve 5 q
  rw [←hqa] at sa oa
  obtain ⟨sb,ob⟩ := run_from (D:=9) (by decide) hqb (show W 9 5 (-40) = (0,2) by decide)
  change (9:ℤ)*(shortcutStep^[5] b:ℕ)=_ at sb
  refine ⟨by rwa [he], ?_, by rwa [he], oa,ob⟩
  rw [he]
  omega

/-- Parameters of the paper chart. `height` is the high label, not its clock. -/
abbrev phaseC (M : ℕ) := (M+1)/2-15
abbrev low (M s : ℕ) := 3^(phaseC M)*s+2
abbrev height (M s : ℕ) := 3^(M-17)*s-1
abbrev partner (M s : ℕ) := 2^(M-16)*3^(phaseC M+6)*s
abbrev suffix (n : ℕ) := 13+3*n

structure Contacts (x s M n w : ℕ) : Prop where
  partner_pos : 0 < partner M s
  phi_x : Phi x = 0
  phi_y : Phi (partner M s) = 0
  low_x : shortcutStep^[M+suffix n+5] x = (w-5)/32
  low_y : shortcutStep^[M-16+suffix n+5] (partner M s) = (w-5)/32
  low_pos : 2 < (w-5)/32
  high_eq : shortcutStep^[M+3] (9*x+2) = shortcutStep^[M-16+3] (9*partner M s+2)
  high_pos : 2 < shortcutStep^[M+3] (9*x+2)
  low_save : odds (M+suffix n+5) x = odds (M-16+suffix n+5) (partner M s)+phaseC M+17
  high_save : odds (M+3) (9*x+2) = odds (M-16+3) (9*partner M s+2)+phaseC M+17

/-- The two actual contacts, with no size condition or shared receiver clock. -/
theorem contacts {x s M n w : ℕ} (_xp : 0 < x) (sp : 0 < s) (_sodd : s%2=1)
    (hm : 33 ≤ M) (hmo : M%2=1) (chart : 3^11*x+473632 = 2^M*s)
    (h8 : height M s % 8 = 6) (hn : 4 ≤ n)
    (lock : 2^(suffix n)*w=3^(10+2*n-8)*(6561*low M s+14329)) (hw : w%32=5) :
    Contacts x s M n w := by
  let m := (M-33)/2
  let k := n-4
  have em : M=33+2*m := by dsimp [m]; omega
  have ec : phaseC M = m+2 := by dsimp [phaseC]; omega
  have eg : M-16=17+2*m := by omega
  have eh : M-17=16+2*m := by omega
  have er : suffix n=25+3*k := by dsimp [suffix,k]; omega
  have ea : 10+2*n-8=10+2*k := by dsimp [k]; omega
  let y := partner M s
  let l := low M s
  let h := height M s
  let b := 3^(m+8)*s
  have ey : y=2^(M-16)*b := by dsimp [y,partner,b]; rw [ec]; ring
  have ch : 3^11*x+473632=2^(33+2*m)*s := by rwa [←em]
  obtain ⟨lx,ox⟩ := low_seam ch
  rw [←em,←ec] at lx
  rw [←em] at ox
  change shortcutStep^[M] x=l at lx
  obtain ⟨ht,oh⟩ := high_seam ch
  rw [←em,←eh] at ht
  rw [←em] at oh
  have hx : shortcutStep^[M] (9*x+2)=h := by dsimp [h,height]; omega
  obtain ⟨ly,oy⟩ := halve (M-16) b
  rw [←ey] at ly oy
  have hyin : (2:ℕ)^(17+2*m)*3^(m+8)*s=y := by rw [ey,eg]; dsimp [b]; ring
  obtain ⟨hty,ohy⟩ := helper_high m s
  rw [hyin,←eg,←eh] at hty
  rw [hyin,←eg] at ohy
  have hxi : h+1=3^(M-17)*s := by rw [←hx]; exact ht
  have hy : shortcutStep^[M-16] (9*y+2)=9*h+10 := by omega
  change h%8=6 at h8
  obtain ⟨hf,phf,oxf,oyf⟩ := high_finish h8
  have rel : b+1458=729*l := by
    dsimp [b,l,low]; rw [ec,show m+8=(m+2)+6 by omega,pow_add]; ring
  have wlock : 2^(25+3*k)*w=3^(10+2*k)*(6561*l+14329) := by
    change 2^(suffix n)*w=3^(10+2*n-8)*(6561*l+14329) at lock
    rwa [er,ea] at lock
  obtain ⟨lxt,lyt,olxt,olyt⟩ := low_period rel wlock
  rw [←er] at lxt lyt olxt olyt
  obtain ⟨lfx,lfy,plf,olxf,olyf⟩ := low_finish lxt lyt hw
  have eP (g : ℕ) (hg : 6 ≤ g) : (2:ℕ)^g=64*2^(g-6) := by
    calc
      _ = (2:ℕ)^(6+(g-6)) := congrArg ((2:ℕ)^·) (by omega)
      _ = _ := by rw [pow_add]; rfl
  have px : Phi x=0 := by
    have hh : 177147*x+473632=64*(2^(M-6)*s) := by
      rw [eP M (by omega)] at chart
      calc (177147:ℕ)*x+473632 = _ := chart
           _ = _ := by ring
    exact phi_zero (by clear ch chart; omega) (by clear ch chart; omega)
  have py : Phi y=0 := by
    have hh : y=64*(2^(M-16-6)*b) := by rw [ey,eP (M-16) (by omega)]; ring
    exact phi_zero (by clear ch chart; omega) (by clear ch chart; omega)
  have yp : 0<y := by rw [ey]; dsimp [b]; positivity
  refine ⟨yp,px,py,?_,?_,plf,?_,?_,?_,?_⟩
  · rw [tail (M+suffix n) 5,tail M (suffix n),lx]; exact lfx
  · change shortcutStep^[M-16+suffix n+5] y = _
    rw [tail (M-16+suffix n) 5,tail (M-16) (suffix n),ly]; exact lfy
  · change shortcutStep^[M+3] (9*x+2)=shortcutStep^[M-16+3] (9*y+2)
    rw [tail M 3,tail (M-16) 3,hx,hy]; exact hf
  · rw [tail M 3,hx]; exact phf
  · change odds (M+suffix n+5) x=odds (M-16+suffix n+5) y+phaseC M+17
    rw [odds_add (M+suffix n) 5,odds_add (M-16+suffix n) 5,tail M (suffix n),
      tail (M-16) (suffix n),odds_add M (suffix n),odds_add (M-16) (suffix n),
      lx,ly,ox,oy,olxt,olyt,olxf,olyf,ec]
    omega
  · change odds (M+3) (9*x+2)=odds (M-16+3) (9*y+2)+phaseC M+17
    rw [odds_add M 3,odds_add (M-16) 3,hx,hy,oh,ohy,oxf,oyf,ec]
    omega

/-- The guard excludes a minimum of the actual successful-arm first-hit rank. -/
theorem not_rankMin {x s M n w : ℕ} (xp : 0 < x) (sp : 0 < s) (sodd : s%2=1)
    (hm : 33 ≤ M) (hmo : M%2=1) (chart : 3^11*x+473632 = 2^M*s)
    (h8 : height M s % 8 = 6) (hn : 4 ≤ n)
    (lock : 2^(suffix n)*w=3^(10+2*n-8)*(6561*low M s+14329)) (hw : w%32=5) :
    ¬ IsRankMin x := by
  have c := contacts xp sp sodd hm hmo chart h8 hn lock hw
  rintro ⟨_,i,hi,hmin⟩
  have kl := c.low_save
  have kh := c.high_save
  obtain ⟨hyi,hlt⟩ := descent c.low_x c.low_y rfl c.high_eq.symm
    c.low_pos c.high_pos (c.phi_y.trans c.phi_x.symm) (Or.inl (by omega)) (Or.inl (by omega)) i hi
  exact hmin (partner M s) i c.partner_pos hyi hlt

#print axioms contacts
#print axioms not_rankMin
end CollatzConjecture.OddMPeriodThreeDescent
-- END
