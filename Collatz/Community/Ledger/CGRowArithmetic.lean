import Collatz.Community.Ledger.CGWholeClassMergers
/-! Row-matching arithmetic for rows C-G of the 71 pure binary-slope
helper forms (notes n-2d3dd0019b, n-43c0fecfba): the helper and buyer
progressions, their residues, the coefficientwise stock comparison
`buyer < c < 2^30 * buyer`, owner residues, E/F disjointness in w,
and the w-values on the six already-Paid classes of
`CGWholeClassMergers`. Selector/Foot-or-Floor/not-Extra sufficiency
and the necessity projection remain open. -/
namespace CollatzConjecture.CGRowArithmetic

def buyer (w : ℕ) : ℕ := 16126576134864274 + 16231265527136256 * w
def wC (t : ℕ) : ℕ := 30905814 + 43046721 * t
def cC (t : ℕ) : ℕ := 36655530309412597138 + 2 ^ 65 * wC t
def wD (t : ℕ) : ℕ := 937356697 + 1162261467 * t
def cD (t : ℕ) : ℕ := 73311060618825194322 + 2 ^ 66 * wD t
def wE (t : ℕ) : ℕ := 6395 + 6561 * t
def cE (t : ℕ) : ℕ := 1172976969901203120530 + 2 ^ 70 * wE t
def wF (t : ℕ) : ℕ := 2021 + 6561 * t
def cF (t : ℕ) : ℕ := 1172976969901203120530 + 2 ^ 70 * wF t
def wG (t : ℕ) : ℕ := 7954894438 + 10460353203 * t
def cG (t : ℕ) : ℕ := 2345953939802405648786 + 2 ^ 71 * wG t

theorem row_C (t : ℕ) :
    cC t % 576 = 82 ∧ cC t % 9 = 1 ∧ buyer (wC t) % 576 = 82 ∧
    CGWholeClassMergers.hC t % 8 = 7 ∧
    CGWholeClassMergers.hC t % 32768 = 4119 ∧
    buyer (wC t) < cC t ∧ cC t < 2 ^ 30 * buyer (wC t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : cC t = 82 + 576 * (1979554373525815440881229 + 2757193907983953136975872 * t) := by
      unfold cC wC
      ring
    rw [e, Nat.add_mul_mod_self_left]
  · have e : cC t = 1 + 9 * (126691479905652188216398665 + 176460410110973000766455808 * t) := by
      unfold cC wC
      ring
    rw [e, Nat.add_mul_mod_self_left]
  · have e : buyer (wC t) = 82 + 576 * (870903627591772943501 + 1213025622610333925376 * t) := by
      unfold buyer wC
      ring
    rw [e, Nat.add_mul_mod_self_left]
  · have e : CGWholeClassMergers.hC t = 7 + 8 * (603430688469994037762 + 840479776858391445504 * t) := by
      unfold CGWholeClassMergers.hC
      ring
    rw [e, Nat.add_mul_mod_self_left]
  · have e : CGWholeClassMergers.hC t = 4119 + 32768 * (147321945427244638 + 205195258022068224 * t) := by
      unfold CGWholeClassMergers.hC
      ring
    rw [e, Nat.add_mul_mod_self_left]
  · have e : cC t = buyer (wC t) + (1139721678661376832732131328 + 1587444988240133454557085696 * t) := by
      unfold cC wC buyer
      ring
    rw [e]
    exact Nat.lt_add_of_pos_right (by positivity)
  · have e : 2 ^ 30 * buyer (wC t) = cC t + (538631233956998485593595006276206 + 750224786334593821245601430372352 * t) := by
      unfold cC wC buyer
      ring
    rw [e]
    exact Nat.lt_add_of_pos_right (by positivity)

theorem row_D (t : ℕ) :
    cD t % 576 = 82 ∧ cD t % 9 = 1 ∧ buyer (wD t) % 576 = 82 ∧
    CGWholeClassMergers.hD t % 8 = 7 ∧
    CGWholeClassMergers.hD t % 32768 = 2239 ∧
    buyer (wD t) < cD t ∧ cD t < 2 ^ 30 * buyer (wD t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : cD t = 82 + 576 * (120077632733781076352993548 + 148888471031133469396697088 * t) := by
      unfold cD wD
      ring
    rw [e, Nat.add_mul_mod_self_left]
  · have e : cD t = 1 + 9 * (7684968494961988886591587081 + 9528862145992542041388613632 * t) := by
      unfold cD wD
      ring
    rw [e, Nat.add_mul_mod_self_left]
  · have e : buyer (wD t) = 82 + 576 * (26414037254814202999949 + 32751691810479015985152 * t) := by
      unfold buyer wD
      ring
    rw [e, Nat.add_mul_mod_self_left]
  · have e : CGWholeClassMergers.hD t = 7 + 8 * (92652494393349595951383 + 114883079499331380707328 * t) := by
      unfold CGWholeClassMergers.hD
      ring
    rw [e, Nat.add_mul_mod_self_left]
  · have e : CGWholeClassMergers.hD t = 2239 + 32768 * (22620237889001366199 + 28047626830891450368 * t) := by
      unfold CGWholeClassMergers.hD
      ring
    rw [e, Nat.add_mul_mod_self_left]
  · have e : cD t = buyer (wD t) + (69149501969199126998396313024 + 85740894339450042459290075136 * t) := by
      unfold cD wD buyer
      ring
    rw [e]
    exact Nat.lt_add_of_pos_right (by positivity)
  · have e : 2 ^ 30 * buyer (wD t) = cD t + (16336360203007922685616499154724014 + 20256026351154376207192052371292160 * t) := by
      unfold cD wD buyer
      ring
    rw [e]
    exact Nat.lt_add_of_pos_right (by positivity)

theorem row_E (t : ℕ) :
    cE t % 576 = 82 ∧ cE t % 9 = 1 ∧ buyer (wE t) % 576 = 82 ∧
    CGWholeClassMergers.hE t % 8 = 7 ∧
    CGWholeClassMergers.hE t % 32768 = 16551 ∧
    buyer (wE t) < cE t ∧ cE t < 2 ^ 30 * buyer (wE t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : cE t = 82 + 576 * (13109472901836365431453 + 13447676429734263128064 * t) := by
      unfold cE wE
      ring
    rw [e, Nat.add_mul_mod_self_left]
  · have e : cE t = 1 + 9 * (839006265717527387613001 + 860651291502992840196096 * t) := by
      unfold cE wE
      ring
    rw [e, Nat.add_mul_mod_self_left]
  · have e : buyer (wE t) = 82 + 576 * (180234495871825037 + 184884258895036416 * t) := by
      unfold buyer wE
      ring
    rw [e, Nat.add_mul_mod_self_left]
  · have e : CGWholeClassMergers.hE t = 7 + 8 * (409671028182386419732 + 420239888429195722752 * t) := by
      unfold CGWholeClassMergers.hE
      ring
    rw [e, Nat.add_mul_mod_self_left]
  · have e : CGWholeClassMergers.hE t = 16551 + 32768 * (100017340864840434 + 102597629011034112 * t) := by
      unfold CGWholeClassMergers.hE
      ring
    rw [e, Nat.add_mul_mod_self_left]
  · have e : cE t = buyer (wE t) + (7550952576388124317295616 + 7745755130193812020789248 * t) := by
      unfold cE wE buyer
      ring
    rw [e]
    exact Nat.lt_add_of_pos_right (by positivity)
  · have e : 2 ^ 30 * buyer (wE t) = cE t + (111463031158405660353412865646 + 114338599890286977561101598720 * t) := by
      unfold cE wE buyer
      ring
    rw [e]
    exact Nat.lt_add_of_pos_right (by positivity)

theorem row_F (t : ℕ) :
    cF t % 576 = 82 ∧ cF t % 9 = 1 ∧ buyer (wF t) % 576 = 82 ∧
    CGWholeClassMergers.hF t % 8 = 7 ∧
    CGWholeClassMergers.hF t % 32768 = 16551 ∧
    buyer (wF t) < cF t ∧ cF t < 2 ^ 30 * buyer (wF t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : cF t = 82 + 576 * (4144355282013523346077 + 13447676429734263128064 * t) := by
      unfold cF wF
      ring
    rw [e, Nat.add_mul_mod_self_left]
  · have e : cF t = 1 + 9 * (265238738048865494148937 + 860651291502992840196096 * t) := by
      unfold cF wF
      ring
    rw [e, Nat.add_mul_mod_self_left]
  · have e : buyer (wF t) = 82 + 576 * (56978323275134093 + 184884258895036416 * t) := by
      unfold buyer wF
      ring
    rw [e, Nat.add_mul_mod_self_left]
  · have e : CGWholeClassMergers.hF t = 7 + 8 * (129511102562922604564 + 420239888429195722752 * t) := by
      unfold CGWholeClassMergers.hF
      ring
    rw [e, Nat.add_mul_mod_self_left]
  · have e : CGWholeClassMergers.hF t = 16551 + 32768 * (31618921524151026 + 102597629011034112 * t) := by
      unfold CGWholeClassMergers.hF
      ring
    rw [e, Nat.add_mul_mod_self_left]
  · have e : cF t = buyer (wF t) + (2387115822925582970102784 + 7745755130193812020789248 * t) := by
      unfold cF wF buyer
      ring
    rw [e]
    exact Nat.lt_add_of_pos_right (by positivity)
  · have e : 2 ^ 30 * buyer (wF t) = cF t + (35237297898214341979345133166 + 114338599890286977561101598720 * t) := by
      unfold cF wF buyer
      ring
    rw [e]
    exact Nat.lt_add_of_pos_right (by positivity)

theorem row_G (t : ℕ) :
    cG t % 576 = 82 ∧ cG t % 9 = 1 ∧ buyer (wG t) % 576 = 82 ∧
    CGWholeClassMergers.hG t % 8 = 7 ∧
    CGWholeClassMergers.hG t % 32768 = 7359 ∧
    buyer (wG t) < cG t ∧ cG t < 2 ^ 30 * buyer (wG t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : cG t = 82 + 576 * (32609311522108742073844134653 + 42879879656966439186248761344 * t) := by
      unfold cG wG
      ring
    rw [e, Nat.add_mul_mod_self_left]
  · have e : cG t = 1 + 9 * (2086995937414959492726024617801 + 2744312298045852107919920726016 * t) := by
      unfold cG wG
      ring
    rw [e, Nat.add_mul_mod_self_left]
  · have e : buyer (wG t) = 82 + 576 * (224163201179937356002445 + 294765226294311143866368 * t) := by
      unfold buyer wG
      ring
    rw [e, Nat.add_mul_mod_self_left]
  · have e : CGWholeClassMergers.hG t = 7 + 8 * (1019040985065898189807629207 + 1339996239280201224570273792 * t) := by
      unfold CGWholeClassMergers.hG
      ring
    rw [e, Nat.add_mul_mod_self_left]
  · have e : CGWholeClassMergers.hG t = 7359 + 32768 * (248789302994604050246003 + 327147519355517877092352 * t) := by
      unfold CGWholeClassMergers.hG
      ring
    rw [e, Nat.add_mul_mod_self_left]
  · have e : cG t = buyer (wG t) + (18782834318730755790617164151808 + 24698640897642323448060419506176 * t) := by
      unfold cG wG buyer
      ring
    rw [e]
    exact Nat.lt_add_of_pos_right (by positivity)
  · have e : 2 ^ 30 * buyer (wG t) = cG t + (138620618033531201336291876054845038 + 182280310187540798591662544532799488 * t) := by
      unfold cG wG buyer
      ring
    rw [e]
    exact Nat.lt_add_of_pos_right (by positivity)

theorem wE_mod (t : ℕ) : wE t % 6561 = 6395 := by
  have e : wE t = 6395 + 6561 * (0 + 1 * t) := by
    unfold wE
    ring
  rw [e, Nat.add_mul_mod_self_left]

theorem wF_mod (t : ℕ) : wF t % 6561 = 2021 := by
  have e : wF t = 2021 + 6561 * (0 + 1 * t) := by
    unfold wF
    ring
  rw [e, Nat.add_mul_mod_self_left]

theorem wE_ne_wF (t s : ℕ) : wE t ≠ wF s := by
  intro h
  have h2 := congrArg (· % 6561) h
  rw [wE_mod, wF_mod] at h2
  norm_num at h2

theorem wC_paid_class (z : ℕ) :
    wC (195 + 512 * z) = 8425016409 + 22039921152 * z := by
  unfold wC
  ring

theorem wD_paid_class (z : ℕ) :
    wD (291966710 + 536870912 * z) = 339341657617120267 + 623984373770747904 * z := by
  unfold wD
  ring

theorem wE_paid_class (z : ℕ) :
    wE (2292411 + 8388608 * z) = 15040514966 + 55037657088 * z := by
  unfold wE
  ring

theorem wF_paid_class (z : ℕ) :
    wF (7884817 + 8388608 * z) = 51732286358 + 55037657088 * z := by
  unfold wF
  ring

theorem wG1_paid_class (z : ℕ) :
    wG (10089 + 32768 * z) = 105542458359505 + 342764853755904 * z := by
  unfold wG
  ring

theorem wG2_paid_class (z : ℕ) :
    wG (17833 + 32768 * z) = 186547433563537 + 342764853755904 * z := by
  unfold wG
  ring

#print axioms row_C
#print axioms row_G
#print axioms wE_ne_wF
#print axioms wG1_paid_class

end CollatzConjecture.CGRowArithmetic
