import Collatz.Community.Ledger.Row314AffineWordReplay
import Collatz.Ledger.MixedResiduesMore

/-!
# Affine word replay, eight steps at a time

`Row314AffineWordReplay.run h a s` replays `h` shortcut steps on the affine form `a + s * n`,
one step at a time. This module replays eight steps with one table lookup.

* `run_eq`: the closed form. `run h a s` succeeds exactly when `2^h ∣ s`, and then returns
  `(shortcutStep^[h] a, shortcutSlope h a * (s / 2^h))`.
* `rows`, `rowEntry_eq`: the literal table of `(shortcutStep^[8] r, shortcutSlope 8 r)` for
  `r < 256`, sixteen rows of sixteen, checked by kernel decision.
* `packed8`, `entry`, `entry_rows`, `entry_eq`: the same table packed into one numeral, which
  the kernel reads with shifts and masks; `packedTail`, `tailEntry_eq` for `k < 8` steps.
* `fast8`, `fast8_eq_run`: `fast8 a s = run 8 a s` for all `a` and `s`; `tail_eq_run` for `k < 8`.
* `blocks`, `replay`, `replay_eq_run`: `h / 8` blocks of eight and one lookup for the remaining
  `h % 8` steps equal the literal run at every horizon and on every input, so failure and the
  final intercept and stride are preserved (`replay_eq_none_iff`, `replay_eq_some`,
  `replay_eq_some_iff`, `replay_sound`).
-/
namespace CollatzConjecture.Row314VolunteerAffineByteReplay
open Function
open Row314AffineWordReplay (run)
set_option autoImplicit false

/-! ### The closed form of the literal run -/

theorem shortcutStep_add_double (r t : ℕ) :
    shortcutStep (r+2*t) = shortcutStep r+(if Even r then 1 else 3)*t := by
  have he : Even (r+2*t) ↔ Even r := by simp only [Nat.even_iff]; omega
  simp only [shortcutStep, he]
  split_ifs <;> omega

/-- The slope of `k` steps depends only on the residue modulo `2^k`. -/
theorem shortcutSlope_add_pow (k r t : ℕ) :
    shortcutSlope k (r+2^k*t) = shortcutSlope k r := by
  induction k generalizing r t with
  | zero => simp [shortcutSlope]
  | succ k ih =>
    have double : r+2^(k+1)*t = r+2*(2^k*t) := by ring
    have he : Even (r+2^(k+1)*t) ↔ Even r := by
      rw [double]; simp only [Nat.even_iff]; omega
    have step : shortcutStep (r+2^(k+1)*t) =
        shortcutStep r+2^k*((if Even r then 1 else 3)*t) := by
      rw [double, shortcutStep_add_double]; ring
    simp only [shortcutSlope, he]
    rw [step, ih]

/-- The literal run in closed form. -/
theorem run_eq (h a s : ℕ) : run h a s =
    if 2^h ∣ s then some (shortcutStep^[h] a, shortcutSlope h a*(s/2^h)) else none := by
  induction h generalizing a s with
  | zero => simp [run, shortcutSlope]
  | succ h ih =>
    simp only [run]
    by_cases hs : s % 2 = 0
    · rw [ite_eq_left hs]
      have whole : 2*(s/2) = s := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hs)
      have dvd_iff : 2^(h+1) ∣ s ↔ 2^h ∣ s/2 := by
        rw [pow_succ']
        constructor
        · intro d; exact Nat.dvd_div_of_mul_dvd d
        · intro d
          have := Nat.mul_dvd_mul_left 2 d
          rwa [whole] at this
      have quotient : s/2^(h+1) = s/2/2^h := by rw [pow_succ', Nat.div_div_eq_div_mul]
      by_cases ha : a % 2 = 0
      · have ea : Even a := Nat.even_iff.mpr ha
        have st : shortcutStep a = a/2 := by simp only [shortcutStep, ite_eq_left ea]
        have sl : shortcutSlope (h+1) a = shortcutSlope h (a/2) := by
          simp only [shortcutSlope, ite_eq_left ea, st, one_mul]
        rw [ite_eq_left ha, ih, iterate_succ_apply, st, sl, quotient]
        by_cases d : 2^h ∣ s/2
        · rw [ite_eq_left d, ite_eq_left (dvd_iff.mpr d)]
        · rw [ite_eq_right d, ite_eq_right (fun w => d (dvd_iff.mp w))]
      · have oa : ¬Even a := fun e => ha (Nat.even_iff.mp e)
        have st : shortcutStep a = (3*a+1)/2 := by simp only [shortcutStep, ite_eq_right oa]
        have sl : shortcutSlope (h+1) a = 3*shortcutSlope h ((3*a+1)/2) := by
          simp only [shortcutSlope, ite_eq_right oa, st]
        have dvd3 : 2^h ∣ 3*(s/2) ↔ 2^h ∣ s/2 :=
          (Nat.Coprime.pow_left h (by decide : Nat.Coprime 2 3)).dvd_mul_left
        rw [ite_eq_right ha, ih, iterate_succ_apply, st, sl, quotient]
        by_cases d : 2^h ∣ s/2
        · rw [ite_eq_left (dvd3.mpr d), ite_eq_left (dvd_iff.mpr d), Nat.mul_div_assoc 3 d]
          congr 2
          ring
        · rw [ite_eq_right (fun w => d (dvd3.mp w)), ite_eq_right (fun w => d (dvd_iff.mp w))]
    · rw [ite_eq_right hs, ite_eq_right]
      intro d
      have two : 2 ∣ s := Nat.dvd_trans (Dvd.intro_left (2^h) rfl) d
      omega

/-- The literal run composes. -/
theorem run_add (i j a s : ℕ) :
    run (i+j) a s = (run i a s).bind fun p => run j p.1 p.2 := by
  induction i generalizing a s with
  | zero => simp [run]
  | succ i ih =>
    rw [Nat.add_right_comm]
    simp only [run]
    by_cases hs : s % 2 = 0
    · by_cases ha : a % 2 = 0
      · simp only [ite_eq_left hs, ite_eq_left ha]; exact ih _ _
      · simp only [ite_eq_left hs, ite_eq_right ha]; exact ih _ _
    · simp only [ite_eq_right hs]; rfl

/-- `k` steps as one affine jump: with `a = r + 2^k * q` and `s = 2^k * u`, the form goes to
`shortcutStep^[k] r + shortcutSlope k r * q` with stride `shortcutSlope k r * u`. -/
theorem jump_eq_run (k a s : ℕ) :
    (if s % 2^k = 0 then
      some (shortcutStep^[k] (a % 2^k)+shortcutSlope k (a % 2^k)*(a/2^k),
        shortcutSlope k (a % 2^k)*(s/2^k))
    else none) = run k a s := by
  have iter := shortcutIterate_add_pow k (a % 2^k) (a/2^k)
  have slope := shortcutSlope_add_pow k (a % 2^k) (a/2^k)
  rw [Nat.mod_add_div] at iter slope
  rw [run_eq, iter, slope]
  by_cases hs : s % 2^k = 0
  · rw [ite_eq_left hs, ite_eq_left (Nat.dvd_of_mod_eq_zero hs)]
  · rw [ite_eq_right hs, ite_eq_right (fun d => hs (Nat.mod_eq_zero_of_dvd d))]

/-! ### The table -/

/-- The literal table: `(shortcutStep^[8] r, shortcutSlope 8 r)` for `r = 16 * i + j`, row `i`,
column `j`. -/
def rows : List (List (ℕ × ℕ)) :=
  [     [(0, 1), (1, 81), (2, 81), (2, 81), (1, 27), (1, 27), (1, 27), (8, 243), (2, 27), (10, 243), (2, 27), (4, 81), (2, 27), (2, 27), (5, 81), (5, 81)],
     [(1, 9), (2, 27), (20, 243), (20, 243), (1, 9), (1, 9), (8, 81), (8, 81), (1, 9), (26, 243), (1, 9), (242, 2187), (10, 81), (10, 81), (10, 81), (91, 729)],
     [(2, 9), (11, 81), (4, 27), (4, 27), (13, 81), (13, 81), (13, 81), (38, 243), (2, 9), (121, 729), (2, 9), (14, 81), (5, 27), (5, 27), (5, 27), (137, 729)],
     [(2, 9), (17, 81), (17, 81), (17, 81), (2, 9), (2, 9), (161, 729), (161, 729), (20, 81), (56, 243), (20, 81), (19, 81), (20, 81), (20, 81), (182, 729), (182, 729)],
     [(1, 3), (7, 27), (22, 81), (22, 81), (8, 27), (8, 27), (8, 27), (206, 729), (26, 81), (71, 243), (26, 81), (8, 27), (26, 81), (26, 81), (76, 243), (76, 243)],
     [(1, 3), (80, 243), (242, 729), (242, 729), (1, 3), (1, 3), (28, 81), (28, 81), (10, 27), (29, 81), (10, 27), (263, 729), (10, 27), (10, 27), (91, 243), (91, 243)],
     [(4, 9), (94, 243), (11, 27), (11, 27), (11, 27), (11, 27), (11, 27), (890, 2187), (4, 9), (101, 243), (4, 9), (103, 243), (107, 243), (107, 243), (107, 243), (319, 729)],
     [(13, 27), (4, 9), (37, 81), (37, 81), (13, 27), (13, 27), (38, 81), (38, 81), (40, 81), (350, 729), (40, 81), (118, 243), (121, 243), (121, 243), (364, 729), (1093, 2187)],
     [(2, 3), (125, 243), (14, 27), (14, 27), (44, 81), (44, 81), (44, 81), (43, 81), (5, 9), (395, 729), (5, 9), (134, 243), (5, 9), (5, 9), (137, 243), (137, 243)],
     [(17, 27), (47, 81), (47, 81), (47, 81), (17, 27), (17, 27), (16, 27), (16, 27), (17, 27), (49, 81), (17, 27), (445, 729), (152, 243), (152, 243), (152, 243), (1367, 2187)],
     [(2, 3), (155, 243), (53, 81), (53, 81), (161, 243), (161, 243), (161, 243), (479, 729), (2, 3), (1457, 2187), (2, 3), (164, 243), (56, 81), (56, 81), (56, 81), (167, 243)],
     [(20, 27), (19, 27), (19, 27), (19, 27), (20, 27), (20, 27), (175, 243), (175, 243), (20, 27), (59, 81), (20, 27), (179, 243), (182, 243), (182, 243), (182, 243), (1640, 2187)],
     [(8, 9), (62, 81), (188, 243), (188, 243), (7, 9), (7, 9), (7, 9), (190, 243), (22, 27), (64, 81), (22, 27), (65, 81), (22, 27), (22, 27), (593, 729), (593, 729)],
     [(8, 9), (67, 81), (202, 243), (202, 243), (8, 9), (8, 9), (206, 243), (206, 243), (71, 81), (23, 27), (71, 81), (209, 243), (71, 81), (71, 81), (638, 729), (638, 729)],
     [(26, 27), (647, 729), (8, 9), (8, 9), (74, 81), (74, 81), (74, 81), (661, 729), (26, 27), (668, 729), (26, 27), (674, 729), (76, 81), (76, 81), (76, 81), (2051, 2187)],
     [(80, 81), (26, 27), (233, 243), (233, 243), (80, 81), (80, 81), (236, 243), (236, 243), (242, 243), (238, 243), (242, 243), (719, 729), (728, 729), (728, 729), (2186, 2187), (6560, 6561)]]

/-- Element `n` of a list, with a default. -/
def pick {α : Type} (d : α) : List α → ℕ → α
  | [], _ => d
  | x :: _, 0 => x
  | _ :: xs, n+1 => pick d xs n

/-- The entry of a residue, read from the literal table. -/
def rowEntry (r : ℕ) : ℕ × ℕ := pick (0, 0) (pick [] rows (r/16)) (r % 16)

theorem rows_shape : rows.length = 16 ∧ (rows.all fun row => row.length == 16) = true := by
  decide +kernel

/-- All 256 entries of the literal table. -/
theorem rowEntry_eq : ∀ r < 256, rowEntry r = (shortcutStep^[8] r, shortcutSlope 8 r) := by
  decide +kernel

/-- Entry `i` of a table packed into one numeral, 32 bits an entry: the first component in the
high sixteen bits, the second in the low sixteen. The kernel evaluates this with a few
arithmetic operations, where a list lookup costs one reduction for each element passed.

The routines below are written with `Nat.add`, `Nat.mul`, `Nat.div`, `Nat.mod`, `Nat.pow`,
`Nat.beq` and `bif`, which the kernel evaluates on numerals without unfolding instances;
`fast8_eq_run` and `tail_eq_run` relate them to the usual notation. -/
def unpack (table i : ℕ) : ℕ × ℕ :=
  (Nat.land (Nat.shiftRight table (Nat.add (Nat.mul 32 i) 16)) 65535,
    Nat.land (Nat.shiftRight table (Nat.mul 32 i)) 65535)

/-- The table `rows`, packed: entry `r` at bits `32 * r`. -/
def packed8 : ℕ :=
  109182998171904951773030101612679039390814926351372262695110853220901907340909105445618897716730239329861260863924065983248022113449368417432711478724735640608955153940352676035187481611131511289735199246390033168478630729500151351764269566346764476184688235221543618373108155272760592276650884981192358676356897907592749398388720120904349147936222469809491242317086946333917273343930937467963920981983535896685378193362696793271544455869999736474366446434040444986013026234165353971383424344990181813936362522525323792452522475019556221784430432701661456804870162796909132267785795693537628679331126485444094767675800789619704956591211224293536780663661990144188165351152848015525271415884231598518076408860986498998947212708442475714134138300422153476867966333761173745696373789402675024340141275860357804607890387102708761120235058039884700896720346748669215612379670820866267512189665076703373553866165050281851471414067809012166697941225470963386962953989706193295557029052409813645654705262335002938533539500606228064149044983992592595495659779210368369545862095875578117356911737973139785639279121409204623534828084322021855144883422760867046891524698565152622896794809220742183703034067418928434707650716372142113462937746279699836238639729074312468758467633277970427983376308426771545811739725829340918814364548436262684001111377171499965120506086132456598240929452779032294841179883991883389298751163241870362360974956747765356450638624027993491485830353519062438978270482517719533858315598082685862927312714773351556097551438414002065496789803937296107723831121584406647084208212088219675022922512242565699367506260007917586658950302754091533235285355335842496300625003982895625321091616447931843770783907704980796722342044840914015076855197255713134587970372042633777564537541828008080650173823081466323354176455112614861346121510342168024065614644788952727761599951120879604518927063150346178657388208404904738955933063328068813793314735873857313451377425704809497131938366455450006276817761408801786086164823904225115808882089172071252759560720005032524920415783807938330099754731311132023332078920499454286863364201351269086493257946929007584452740753035034833406623111264635996280531304936291987022743613182895837541726985146099842975752866838824106985905658464253974257837519919774970072513488994153479208233776170573742617247650927385774566968711109587712578806191979300659400131029311016992084785349737299614983821806330096243425527877279894470657

/-- The tables for `k < 8` steps, packed: the entry of `r < 2^k` at index `2^k + r`. -/
def packedTail : ℕ :=
  36383237060151245973496986174843308488896430782770392826092869697308442811320843583834167122584171869515965122700996459504759660707675895180153315039362890604259792891822742498106570888027225611956615717500173079208387288580059505497633354201659623235780652712609104451723217553486959229803769990928741545700970644067920461015743364879928816625986001883887669243407648722619795256095830887336432183995176482722649494432436396822625264527636345761453339065343826647880282984924400670657403826846128896320476978049168367909783248402969076328800009097140264912733042827716594946972615687845865095370559949840594333192309887604079219436500050720786060367971620675114799718604610719147931203744085086560506087946149490880809627390879236104302071183881838561217208623478863106847426380102350897361935298385723360992059451908126672356458461248333486958230508759228411478488466795590302216925050009846735570671114535179184433044881784334579917258507205421812885701613072791742888150403324279089295477429660637159439583415849551570753113787868832428710911138418425564496736046419696785712824954065985619439895618782803372017401620459903326670419743603700318239634055565967168156535918263736226964822036081545167138692932242228876087120800180695989752007092739462069570086295774656521529673224148708522526133396298132581066919872647999396056582617264971119279859078544043370441987133968049342353054073803725018330583880004796264418239712381125468890380133475015401980481857290256697629537373325500780306386601217304953488633091512164586470646814437676923638869426980436578342016426085083927036380936533242526049724924753277373112914578824409190773721155008927309723501647445950298511590325660842474703575656613924313617304293501855737780437178077925228618655994993728077982729337618725087963301039724788512205952702854744415086563662242662916943861373743963387289412420865749334943999682623010814617814549647957284727245420080566671875004284702618563329368324345655981916219462759258866364413605382127791459976975962579344056822234457113973611594482605089078501868242098579364292605229710970545286665417348473236038778873263537289080480659306676794052111276579022858198000970264668131051991832462603951800072858983525670489735565726579767093976686409363943735175553286379987749913727719001691663629424180609571234254349359814859185988702946618989623270466135510884096885832710363710376615032230559348739704122120290984326938929680098775308041875646392329118591598089732096000

/-- The table entry of a residue modulo 256, eight steps. -/
def entry (r : ℕ) : ℕ × ℕ := unpack packed8 r

/-- The table entry of a residue modulo `2^k`, `k < 8` steps. -/
def tailEntry (k r : ℕ) : ℕ × ℕ := unpack packedTail (Nat.add (Nat.pow 2 k) r)

/-- The packed table is the literal table. -/
theorem entry_rows : ∀ r < 256, entry r = rowEntry r := by decide +kernel

/-- All 256 entries. -/
theorem entry_eq : ∀ r < 256, entry r = (shortcutStep^[8] r, shortcutSlope 8 r) := by
  decide +kernel

/-- All 255 entries of the short tables. -/
theorem tailEntry_eq :
    ∀ k < 8, ∀ r < 2^k, tailEntry k r = (shortcutStep^[k] r, shortcutSlope k r) := by
  decide +kernel

/-! ### Eight steps at once -/

/-- Eight steps on `a + s * n` by one lookup: `a = r + 256 * q` with entry `(b, e)` goes to
`b + e * q`, and the stride `s = 256 * u` to `e * u`. -/
def fast8 (a s : ℕ) : Option (ℕ × ℕ) :=
  bif Nat.beq (Nat.mod s 256) 0 then
    match entry (Nat.mod a 256) with
    | (b, e) => some (Nat.add b (Nat.mul e (Nat.div a 256)), Nat.mul e (Nat.div s 256))
  else none

theorem cond_beq_zero {α : Type} (x : ℕ) (t e : α) :
    (bif Nat.beq x 0 then t else e) = if x = 0 then t else e := by
  cases h : Nat.beq x 0 with
  | true => rw [ite_eq_left (Nat.eq_of_beq_eq_true h)]; rfl
  | false => rw [ite_eq_right (Nat.ne_of_beq_eq_false h)]; rfl

theorem fast8_eq_run (a s : ℕ) : fast8 a s = run 8 a s := by
  have p : (2:ℕ)^8 = 256 := by norm_num
  have key : entry (Nat.mod a 256) = (shortcutStep^[8] (a % 256), shortcutSlope 8 (a % 256)) :=
    entry_eq (a % 256) (Nat.mod_lt a (by norm_num))
  have jump := jump_eq_run 8 a s
  rw [p] at jump
  unfold fast8
  rw [cond_beq_zero, key]
  exact jump

/-- `k < 8` steps by one lookup. -/
def tail (k a s : ℕ) : Option (ℕ × ℕ) :=
  bif Nat.beq (Nat.mod s (Nat.pow 2 k)) 0 then
    match tailEntry k (Nat.mod a (Nat.pow 2 k)) with
    | (b, e) =>
      some (Nat.add b (Nat.mul e (Nat.div a (Nat.pow 2 k))), Nat.mul e (Nat.div s (Nat.pow 2 k)))
  else none

theorem tail_eq_run (k : ℕ) (small : k < 8) (a s : ℕ) : tail k a s = run k a s := by
  have key : tailEntry k (Nat.mod a (Nat.pow 2 k)) =
      (shortcutStep^[k] (a % 2^k), shortcutSlope k (a % 2^k)) :=
    tailEntry_eq k small (a % 2^k) (Nat.mod_lt a (by positivity))
  unfold tail
  rw [cond_beq_zero, key]
  exact jump_eq_run k a s

/-! ### Every horizon -/

/-- `n` blocks of eight steps, then `rest` steps. -/
def blocks : ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, rest, a, s => tail rest a s
  | n+1, rest, a, s =>
    match fast8 a s with
    | some p => blocks n rest p.1 p.2
    | none => none

theorem blocks_eq_run (n rest : ℕ) (small : rest < 8) (a s : ℕ) :
    blocks n rest a s = run (8*n+rest) a s := by
  induction n generalizing a s with
  | zero =>
    simp only [blocks]
    rw [tail_eq_run rest small, Nat.mul_zero, Nat.zero_add]
  | succ n ih =>
    have shape : 8*(n+1)+rest = 8+(8*n+rest) := by ring
    rw [shape, run_add, ← fast8_eq_run]
    simp only [blocks]
    cases fast8 a s with
    | none => rfl
    | some p => exact ih p.1 p.2

/-- The block-and-remainder replay: `h / 8` lookups of eight steps and one lookup of `h % 8`. -/
def replay (h a s : ℕ) : Option (ℕ × ℕ) := blocks (Nat.div h 8) (Nat.mod h 8) a s

/-- The block-and-remainder replay is the literal run, at every horizon and on every input. -/
theorem replay_eq_run (h a s : ℕ) : replay h a s = run h a s := by
  show blocks (h/8) (h % 8) a s = run h a s
  rw [blocks_eq_run _ _ (Nat.mod_lt h (by norm_num)), Nat.div_add_mod]

theorem replay_eq_some_iff (h a s b t : ℕ) :
    replay h a s = some (b, t) ↔ run h a s = some (b, t) := by rw [replay_eq_run]

/-- Failure is preserved, and is exactly the failure of `2^h ∣ s`. -/
theorem replay_eq_none_iff (h a s : ℕ) : replay h a s = none ↔ ¬2^h ∣ s := by
  rw [replay_eq_run, run_eq]
  by_cases d : 2^h ∣ s
  · simp [d]
  · simp [d]

/-- The final intercept and stride are those of the shortcut iterate. -/
theorem replay_eq_some (h a s : ℕ) (d : 2^h ∣ s) :
    replay h a s = some (shortcutStep^[h] a, shortcutSlope h a*(s/2^h)) := by
  rw [replay_eq_run, run_eq, ite_eq_left d]

/-- Soundness of the fast replay, as for the literal run. -/
theorem replay_sound (h a s b e : ℕ) (ok : replay h a s = some (b, e)) (n : ℕ) :
    shortcutStep^[h] (a+s*n) = b+e*n :=
  Row314AffineWordReplay.sound h a s b e ((replay_eq_some_iff h a s b e).mp ok) n

#print axioms run_eq
#print axioms run_add
#print axioms jump_eq_run
#print axioms rows_shape
#print axioms rowEntry_eq
#print axioms entry_rows
#print axioms entry_eq
#print axioms tailEntry_eq
#print axioms cond_beq_zero
#print axioms fast8_eq_run
#print axioms tail_eq_run
#print axioms blocks_eq_run
#print axioms replay_eq_run
#print axioms replay_eq_some_iff
#print axioms replay_eq_none_iff
#print axioms replay_eq_some
#print axioms replay_sound
end CollatzConjecture.Row314VolunteerAffineByteReplay
