import Mathlib

/-! First phase-82 even-unit classes at `s = 18`, both arms.

For the obstruction family of the predecessor task (lean-57a24ea6a5e2):
`y(z) = 262304718786913582738 + 3^34 * 2^15 * z` and `U(z) = 3 * y(z) + 50`,
with `T` the shortcut step (`x / 2` if even, `(3 * x + 1) / 2` if odd):

- on `z = 56 + 512 * w`: `T^18 (y z) = 257499315475717126546 +
  2334271768138930329792 * w`, with value `% 576 = 82`, positive, even,
  and `% 9 = 1`;
- on `z = 288 + 512 * w`: `T^18 (U z) = 11836945893723029390098 +
  21008445913250372968128 * w`, with value `% 576 = 82`;
- no phase-82 residue (`82 [MOD 576]`) occurs at any clock
  `1 <= s <= 17` on either arm, for any `w` (the `s = 0` boundary is
  excluded): every slope along both traces is divisible by `576`, so
  each value's residue mod `576` is constant in `w`, and it first
  equals `82` at `s = 18`.

Each step is a separate affine lemma proved by `omega` from the explicit
form `b + a * w`; parity patterns are constant in `w` because every slope
is even at every step. Membership/rank links to the guarded reduction are
not claimed here. -/
namespace CollatzConjecture.Phase82S18Muse

/-- Shortcut step: halve when even, else `(3 * x + 1) / 2`. -/
def T (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- The lower arm family `y(z) = 262304718786913582738 + 3^34 * 2^15 * z`
(slope written as its literal value `546477889934674132992`). -/
def Y (z : ℕ) : ℕ := 262304718786913582738 + 546477889934674132992 * z

/-- The upper arm family `U(z) = 3 * y(z) + 50`. -/
def U (z : ℕ) : ℕ := 3 * Y z + 50

/-- `y (56 + 512 * w)` in affine form in `w`. -/
theorem y_at (w : ℕ) : Y (56 + 512 * w) =
    30865066555128665030290 + 279796679646553156091904 * w := by
  unfold Y; omega

/-- `U (288 + 512 * w)` in affine form in `w`. -/
theorem u_at (w : ℕ) : U (288 + 512 * w) =
    472943811059919191653352 + 839390038939659468275712 * w := by
  unfold U Y; omega

/-- Steps of the `Y` arm trace. -/
theorem stepY01 (w : ℕ) :
    T (30865066555128665030290 + 279796679646553156091904 * w) = 15432533277564332515145 + 139898339823276578045952 * w := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem stepY02 (w : ℕ) :
    T (15432533277564332515145 + 139898339823276578045952 * w) = 23148799916346498772718 + 209847509734914867068928 * w := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem stepY03 (w : ℕ) :
    T (23148799916346498772718 + 209847509734914867068928 * w) = 11574399958173249386359 + 104923754867457433534464 * w := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem stepY04 (w : ℕ) :
    T (11574399958173249386359 + 104923754867457433534464 * w) = 17361599937259874079539 + 157385632301186150301696 * w := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem stepY05 (w : ℕ) :
    T (17361599937259874079539 + 157385632301186150301696 * w) = 26042399905889811119309 + 236078448451779225452544 * w := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem stepY06 (w : ℕ) :
    T (26042399905889811119309 + 236078448451779225452544 * w) = 39063599858834716678964 + 354117672677668838178816 * w := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem stepY07 (w : ℕ) :
    T (39063599858834716678964 + 354117672677668838178816 * w) = 19531799929417358339482 + 177058836338834419089408 * w := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem stepY08 (w : ℕ) :
    T (19531799929417358339482 + 177058836338834419089408 * w) = 9765899964708679169741 + 88529418169417209544704 * w := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem stepY09 (w : ℕ) :
    T (9765899964708679169741 + 88529418169417209544704 * w) = 14648849947063018754612 + 132794127254125814317056 * w := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem stepY10 (w : ℕ) :
    T (14648849947063018754612 + 132794127254125814317056 * w) = 7324424973531509377306 + 66397063627062907158528 * w := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem stepY11 (w : ℕ) :
    T (7324424973531509377306 + 66397063627062907158528 * w) = 3662212486765754688653 + 33198531813531453579264 * w := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem stepY12 (w : ℕ) :
    T (3662212486765754688653 + 33198531813531453579264 * w) = 5493318730148632032980 + 49797797720297180368896 * w := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem stepY13 (w : ℕ) :
    T (5493318730148632032980 + 49797797720297180368896 * w) = 2746659365074316016490 + 24898898860148590184448 * w := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem stepY14 (w : ℕ) :
    T (2746659365074316016490 + 24898898860148590184448 * w) = 1373329682537158008245 + 12449449430074295092224 * w := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem stepY15 (w : ℕ) :
    T (1373329682537158008245 + 12449449430074295092224 * w) = 2059994523805737012368 + 18674174145111442638336 * w := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem stepY16 (w : ℕ) :
    T (2059994523805737012368 + 18674174145111442638336 * w) = 1029997261902868506184 + 9337087072555721319168 * w := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem stepY17 (w : ℕ) :
    T (1029997261902868506184 + 9337087072555721319168 * w) = 514998630951434253092 + 4668543536277860659584 * w := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem stepY18 (w : ℕ) :
    T (514998630951434253092 + 4668543536277860659584 * w) = 257499315475717126546 + 2334271768138930329792 * w := by
  unfold T
  rw [if_pos (by omega)]
  omega

/-- Iterates of the `Y` arm trace: `T^[s]` at every `s <= 18`. -/
theorem iterY01 (w : ℕ) :
    T^[1] (30865066555128665030290 + 279796679646553156091904 * w) = 15432533277564332515145 + 139898339823276578045952 * w := by
  rw [Function.iterate_one]
  exact stepY01 w

theorem iterY02 (w : ℕ) :
    T^[2] (30865066555128665030290 + 279796679646553156091904 * w) = 23148799916346498772718 + 209847509734914867068928 * w := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply',
    iterY01]
  exact stepY02 w

theorem iterY03 (w : ℕ) :
    T^[3] (30865066555128665030290 + 279796679646553156091904 * w) = 11574399958173249386359 + 104923754867457433534464 * w := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply',
    iterY02]
  exact stepY03 w

theorem iterY04 (w : ℕ) :
    T^[4] (30865066555128665030290 + 279796679646553156091904 * w) = 17361599937259874079539 + 157385632301186150301696 * w := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, Function.iterate_succ_apply',
    iterY03]
  exact stepY04 w

theorem iterY05 (w : ℕ) :
    T^[5] (30865066555128665030290 + 279796679646553156091904 * w) = 26042399905889811119309 + 236078448451779225452544 * w := by
  rw [show (5 : ℕ) = 4 + 1 from rfl, Function.iterate_succ_apply',
    iterY04]
  exact stepY05 w

theorem iterY06 (w : ℕ) :
    T^[6] (30865066555128665030290 + 279796679646553156091904 * w) = 39063599858834716678964 + 354117672677668838178816 * w := by
  rw [show (6 : ℕ) = 5 + 1 from rfl, Function.iterate_succ_apply',
    iterY05]
  exact stepY06 w

theorem iterY07 (w : ℕ) :
    T^[7] (30865066555128665030290 + 279796679646553156091904 * w) = 19531799929417358339482 + 177058836338834419089408 * w := by
  rw [show (7 : ℕ) = 6 + 1 from rfl, Function.iterate_succ_apply',
    iterY06]
  exact stepY07 w

theorem iterY08 (w : ℕ) :
    T^[8] (30865066555128665030290 + 279796679646553156091904 * w) = 9765899964708679169741 + 88529418169417209544704 * w := by
  rw [show (8 : ℕ) = 7 + 1 from rfl, Function.iterate_succ_apply',
    iterY07]
  exact stepY08 w

theorem iterY09 (w : ℕ) :
    T^[9] (30865066555128665030290 + 279796679646553156091904 * w) = 14648849947063018754612 + 132794127254125814317056 * w := by
  rw [show (9 : ℕ) = 8 + 1 from rfl, Function.iterate_succ_apply',
    iterY08]
  exact stepY09 w

theorem iterY10 (w : ℕ) :
    T^[10] (30865066555128665030290 + 279796679646553156091904 * w) = 7324424973531509377306 + 66397063627062907158528 * w := by
  rw [show (10 : ℕ) = 9 + 1 from rfl, Function.iterate_succ_apply',
    iterY09]
  exact stepY10 w

theorem iterY11 (w : ℕ) :
    T^[11] (30865066555128665030290 + 279796679646553156091904 * w) = 3662212486765754688653 + 33198531813531453579264 * w := by
  rw [show (11 : ℕ) = 10 + 1 from rfl, Function.iterate_succ_apply',
    iterY10]
  exact stepY11 w

theorem iterY12 (w : ℕ) :
    T^[12] (30865066555128665030290 + 279796679646553156091904 * w) = 5493318730148632032980 + 49797797720297180368896 * w := by
  rw [show (12 : ℕ) = 11 + 1 from rfl, Function.iterate_succ_apply',
    iterY11]
  exact stepY12 w

theorem iterY13 (w : ℕ) :
    T^[13] (30865066555128665030290 + 279796679646553156091904 * w) = 2746659365074316016490 + 24898898860148590184448 * w := by
  rw [show (13 : ℕ) = 12 + 1 from rfl, Function.iterate_succ_apply',
    iterY12]
  exact stepY13 w

theorem iterY14 (w : ℕ) :
    T^[14] (30865066555128665030290 + 279796679646553156091904 * w) = 1373329682537158008245 + 12449449430074295092224 * w := by
  rw [show (14 : ℕ) = 13 + 1 from rfl, Function.iterate_succ_apply',
    iterY13]
  exact stepY14 w

theorem iterY15 (w : ℕ) :
    T^[15] (30865066555128665030290 + 279796679646553156091904 * w) = 2059994523805737012368 + 18674174145111442638336 * w := by
  rw [show (15 : ℕ) = 14 + 1 from rfl, Function.iterate_succ_apply',
    iterY14]
  exact stepY15 w

theorem iterY16 (w : ℕ) :
    T^[16] (30865066555128665030290 + 279796679646553156091904 * w) = 1029997261902868506184 + 9337087072555721319168 * w := by
  rw [show (16 : ℕ) = 15 + 1 from rfl, Function.iterate_succ_apply',
    iterY15]
  exact stepY16 w

theorem iterY17 (w : ℕ) :
    T^[17] (30865066555128665030290 + 279796679646553156091904 * w) = 514998630951434253092 + 4668543536277860659584 * w := by
  rw [show (17 : ℕ) = 16 + 1 from rfl, Function.iterate_succ_apply',
    iterY16]
  exact stepY17 w

theorem iterY18 (w : ℕ) :
    T^[18] (30865066555128665030290 + 279796679646553156091904 * w) = 257499315475717126546 + 2334271768138930329792 * w := by
  rw [show (18 : ℕ) = 17 + 1 from rfl, Function.iterate_succ_apply',
    iterY17]
  exact stepY18 w

/-- Steps of the `U` arm trace. -/
theorem stepU01 (w : ℕ) :
    T (472943811059919191653352 + 839390038939659468275712 * w) = 236471905529959595826676 + 419695019469829734137856 * w := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem stepU02 (w : ℕ) :
    T (236471905529959595826676 + 419695019469829734137856 * w) = 118235952764979797913338 + 209847509734914867068928 * w := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem stepU03 (w : ℕ) :
    T (118235952764979797913338 + 209847509734914867068928 * w) = 59117976382489898956669 + 104923754867457433534464 * w := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem stepU04 (w : ℕ) :
    T (59117976382489898956669 + 104923754867457433534464 * w) = 88676964573734848435004 + 157385632301186150301696 * w := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem stepU05 (w : ℕ) :
    T (88676964573734848435004 + 157385632301186150301696 * w) = 44338482286867424217502 + 78692816150593075150848 * w := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem stepU06 (w : ℕ) :
    T (44338482286867424217502 + 78692816150593075150848 * w) = 22169241143433712108751 + 39346408075296537575424 * w := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem stepU07 (w : ℕ) :
    T (22169241143433712108751 + 39346408075296537575424 * w) = 33253861715150568163127 + 59019612112944806363136 * w := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem stepU08 (w : ℕ) :
    T (33253861715150568163127 + 59019612112944806363136 * w) = 49880792572725852244691 + 88529418169417209544704 * w := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem stepU09 (w : ℕ) :
    T (49880792572725852244691 + 88529418169417209544704 * w) = 74821188859088778367037 + 132794127254125814317056 * w := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem stepU10 (w : ℕ) :
    T (74821188859088778367037 + 132794127254125814317056 * w) = 112231783288633167550556 + 199191190881188721475584 * w := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem stepU11 (w : ℕ) :
    T (112231783288633167550556 + 199191190881188721475584 * w) = 56115891644316583775278 + 99595595440594360737792 * w := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem stepU12 (w : ℕ) :
    T (56115891644316583775278 + 99595595440594360737792 * w) = 28057945822158291887639 + 49797797720297180368896 * w := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem stepU13 (w : ℕ) :
    T (28057945822158291887639 + 49797797720297180368896 * w) = 42086918733237437831459 + 74696696580445770553344 * w := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem stepU14 (w : ℕ) :
    T (42086918733237437831459 + 74696696580445770553344 * w) = 63130378099856156747189 + 112045044870668655830016 * w := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem stepU15 (w : ℕ) :
    T (63130378099856156747189 + 112045044870668655830016 * w) = 94695567149784235120784 + 168067567306002983745024 * w := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem stepU16 (w : ℕ) :
    T (94695567149784235120784 + 168067567306002983745024 * w) = 47347783574892117560392 + 84033783653001491872512 * w := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem stepU17 (w : ℕ) :
    T (47347783574892117560392 + 84033783653001491872512 * w) = 23673891787446058780196 + 42016891826500745936256 * w := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem stepU18 (w : ℕ) :
    T (23673891787446058780196 + 42016891826500745936256 * w) = 11836945893723029390098 + 21008445913250372968128 * w := by
  unfold T
  rw [if_pos (by omega)]
  omega

/-- Iterates of the `U` arm trace: `T^[s]` at every `s <= 18`. -/
theorem iterU01 (w : ℕ) :
    T^[1] (472943811059919191653352 + 839390038939659468275712 * w) = 236471905529959595826676 + 419695019469829734137856 * w := by
  rw [Function.iterate_one]
  exact stepU01 w

theorem iterU02 (w : ℕ) :
    T^[2] (472943811059919191653352 + 839390038939659468275712 * w) = 118235952764979797913338 + 209847509734914867068928 * w := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply',
    iterU01]
  exact stepU02 w

theorem iterU03 (w : ℕ) :
    T^[3] (472943811059919191653352 + 839390038939659468275712 * w) = 59117976382489898956669 + 104923754867457433534464 * w := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply',
    iterU02]
  exact stepU03 w

theorem iterU04 (w : ℕ) :
    T^[4] (472943811059919191653352 + 839390038939659468275712 * w) = 88676964573734848435004 + 157385632301186150301696 * w := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, Function.iterate_succ_apply',
    iterU03]
  exact stepU04 w

theorem iterU05 (w : ℕ) :
    T^[5] (472943811059919191653352 + 839390038939659468275712 * w) = 44338482286867424217502 + 78692816150593075150848 * w := by
  rw [show (5 : ℕ) = 4 + 1 from rfl, Function.iterate_succ_apply',
    iterU04]
  exact stepU05 w

theorem iterU06 (w : ℕ) :
    T^[6] (472943811059919191653352 + 839390038939659468275712 * w) = 22169241143433712108751 + 39346408075296537575424 * w := by
  rw [show (6 : ℕ) = 5 + 1 from rfl, Function.iterate_succ_apply',
    iterU05]
  exact stepU06 w

theorem iterU07 (w : ℕ) :
    T^[7] (472943811059919191653352 + 839390038939659468275712 * w) = 33253861715150568163127 + 59019612112944806363136 * w := by
  rw [show (7 : ℕ) = 6 + 1 from rfl, Function.iterate_succ_apply',
    iterU06]
  exact stepU07 w

theorem iterU08 (w : ℕ) :
    T^[8] (472943811059919191653352 + 839390038939659468275712 * w) = 49880792572725852244691 + 88529418169417209544704 * w := by
  rw [show (8 : ℕ) = 7 + 1 from rfl, Function.iterate_succ_apply',
    iterU07]
  exact stepU08 w

theorem iterU09 (w : ℕ) :
    T^[9] (472943811059919191653352 + 839390038939659468275712 * w) = 74821188859088778367037 + 132794127254125814317056 * w := by
  rw [show (9 : ℕ) = 8 + 1 from rfl, Function.iterate_succ_apply',
    iterU08]
  exact stepU09 w

theorem iterU10 (w : ℕ) :
    T^[10] (472943811059919191653352 + 839390038939659468275712 * w) = 112231783288633167550556 + 199191190881188721475584 * w := by
  rw [show (10 : ℕ) = 9 + 1 from rfl, Function.iterate_succ_apply',
    iterU09]
  exact stepU10 w

theorem iterU11 (w : ℕ) :
    T^[11] (472943811059919191653352 + 839390038939659468275712 * w) = 56115891644316583775278 + 99595595440594360737792 * w := by
  rw [show (11 : ℕ) = 10 + 1 from rfl, Function.iterate_succ_apply',
    iterU10]
  exact stepU11 w

theorem iterU12 (w : ℕ) :
    T^[12] (472943811059919191653352 + 839390038939659468275712 * w) = 28057945822158291887639 + 49797797720297180368896 * w := by
  rw [show (12 : ℕ) = 11 + 1 from rfl, Function.iterate_succ_apply',
    iterU11]
  exact stepU12 w

theorem iterU13 (w : ℕ) :
    T^[13] (472943811059919191653352 + 839390038939659468275712 * w) = 42086918733237437831459 + 74696696580445770553344 * w := by
  rw [show (13 : ℕ) = 12 + 1 from rfl, Function.iterate_succ_apply',
    iterU12]
  exact stepU13 w

theorem iterU14 (w : ℕ) :
    T^[14] (472943811059919191653352 + 839390038939659468275712 * w) = 63130378099856156747189 + 112045044870668655830016 * w := by
  rw [show (14 : ℕ) = 13 + 1 from rfl, Function.iterate_succ_apply',
    iterU13]
  exact stepU14 w

theorem iterU15 (w : ℕ) :
    T^[15] (472943811059919191653352 + 839390038939659468275712 * w) = 94695567149784235120784 + 168067567306002983745024 * w := by
  rw [show (15 : ℕ) = 14 + 1 from rfl, Function.iterate_succ_apply',
    iterU14]
  exact stepU15 w

theorem iterU16 (w : ℕ) :
    T^[16] (472943811059919191653352 + 839390038939659468275712 * w) = 47347783574892117560392 + 84033783653001491872512 * w := by
  rw [show (16 : ℕ) = 15 + 1 from rfl, Function.iterate_succ_apply',
    iterU15]
  exact stepU16 w

theorem iterU17 (w : ℕ) :
    T^[17] (472943811059919191653352 + 839390038939659468275712 * w) = 23673891787446058780196 + 42016891826500745936256 * w := by
  rw [show (17 : ℕ) = 16 + 1 from rfl, Function.iterate_succ_apply',
    iterU16]
  exact stepU17 w

theorem iterU18 (w : ℕ) :
    T^[18] (472943811059919191653352 + 839390038939659468275712 * w) = 11836945893723029390098 + 21008445913250372968128 * w := by
  rw [show (18 : ℕ) = 17 + 1 from rfl, Function.iterate_succ_apply',
    iterU17]
  exact stepU18 w


/-- Upper contact on the lower arm: `T^18 (y (56 + 512 * w))` in affine form. -/
theorem contact_y (w : ℕ) : T^[18] (Y (56 + 512 * w)) =
    257499315475717126546 + 2334271768138930329792 * w := by
  rw [y_at]
  exact iterY18 w

/-- Upper contact on the upper arm: `T^18 (U (288 + 512 * w))` in affine form. -/
theorem contact_u (w : ℕ) : T^[18] (U (288 + 512 * w)) =
    11836945893723029390098 + 21008445913250372968128 * w := by
  rw [u_at]
  exact iterU18 w

/-- The lower-arm `s = 18` value is `82 [MOD 576]`, positive, even, `1 [MOD 9]`. -/
theorem y18_facts (w : ℕ) :
    (T^[18] (Y (56 + 512 * w))) % 576 = 82 ∧
    0 < T^[18] (Y (56 + 512 * w)) ∧
    (T^[18] (Y (56 + 512 * w))) % 2 = 0 ∧
    (T^[18] (Y (56 + 512 * w))) % 9 = 1 := by
  rw [contact_y]
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- The upper-arm `s = 18` value is `82 [MOD 576]`. -/
theorem u18_facts (w : ℕ) :
    (T^[18] (U (288 + 512 * w))) % 576 = 82 := by
  rw [contact_u]
  omega


/-- No phase-82 residue on the `Y` arm at any clock `1 <= s <= 17`. -/
theorem y_no82 (w : ℕ) (s : ℕ) (h1 : 1 <= s) (h17 : s <= 17) :
    (T^[s] (Y (56 + 512 * w))) % 576 ≠ 82 := by
  rw [y_at]
  interval_cases s
  · rw [iterY01]; omega
  · rw [iterY02]; omega
  · rw [iterY03]; omega
  · rw [iterY04]; omega
  · rw [iterY05]; omega
  · rw [iterY06]; omega
  · rw [iterY07]; omega
  · rw [iterY08]; omega
  · rw [iterY09]; omega
  · rw [iterY10]; omega
  · rw [iterY11]; omega
  · rw [iterY12]; omega
  · rw [iterY13]; omega
  · rw [iterY14]; omega
  · rw [iterY15]; omega
  · rw [iterY16]; omega
  · rw [iterY17]; omega


/-- No phase-82 residue on the `U` arm at any clock `1 <= s <= 17`. -/
theorem u_no82 (w : ℕ) (s : ℕ) (h1 : 1 <= s) (h17 : s <= 17) :
    (T^[s] (U (288 + 512 * w))) % 576 ≠ 82 := by
  rw [u_at]
  interval_cases s
  · rw [iterU01]; omega
  · rw [iterU02]; omega
  · rw [iterU03]; omega
  · rw [iterU04]; omega
  · rw [iterU05]; omega
  · rw [iterU06]; omega
  · rw [iterU07]; omega
  · rw [iterU08]; omega
  · rw [iterU09]; omega
  · rw [iterU10]; omega
  · rw [iterU11]; omega
  · rw [iterU12]; omega
  · rw [iterU13]; omega
  · rw [iterU14]; omega
  · rw [iterU15]; omega
  · rw [iterU16]; omega
  · rw [iterU17]; omega


/-- Bundled package: both `s = 18` contacts and facts, and no phase-82
residue before `s = 18` on either arm. -/
theorem bundled (w : ℕ) :
    T^[18] (Y (56 + 512 * w)) =
      257499315475717126546 + 2334271768138930329792 * w ∧
    (T^[18] (Y (56 + 512 * w))) % 576 = 82 ∧
    0 < T^[18] (Y (56 + 512 * w)) ∧
    (T^[18] (Y (56 + 512 * w))) % 2 = 0 ∧
    (T^[18] (Y (56 + 512 * w))) % 9 = 1 ∧
    T^[18] (U (288 + 512 * w)) =
      11836945893723029390098 + 21008445913250372968128 * w ∧
    (T^[18] (U (288 + 512 * w))) % 576 = 82 ∧
    (∀ s : ℕ, 1 <= s → s <= 17 →
      (T^[s] (Y (56 + 512 * w))) % 576 ≠ 82) ∧
    (∀ s : ℕ, 1 <= s → s <= 17 →
      (T^[s] (U (288 + 512 * w))) % 576 ≠ 82) :=
  ⟨contact_y w, (y18_facts w).1, (y18_facts w).2.1, (y18_facts w).2.2.1,
   (y18_facts w).2.2.2, contact_u w, u18_facts w,
   fun s h1 h17 => y_no82 w s h1 h17, fun s h1 h17 => u_no82 w s h1 h17⟩

#print axioms contact_y
#print axioms contact_u
#print axioms y18_facts
#print axioms u18_facts
#print axioms y_no82
#print axioms u_no82
#print axioms bundled

end CollatzConjecture.Phase82S18Muse
