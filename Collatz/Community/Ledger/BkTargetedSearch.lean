import Mathlib

namespace CollatzConjecture.BkTargetedSearch

open Finset

/-- `fl r = ⌊log₂(3^r)⌋`, the maximal exponent with `2^(fl r) ≤ 3^r`. -/
def fl (r : ℕ) : ℕ := Nat.log 2 (3 ^ r)

lemma fl_spec (r : ℕ) : 2 ^ (fl r) ≤ 3 ^ r ∧ 3 ^ r < 2 ^ (fl r + 1) := by
  constructor
  · exact Nat.pow_log_le_self 2 (by positivity)
  · exact Nat.lt_pow_succ_log_self (by norm_num) (3 ^ r)

/-- A length-`k` word: `e 0 = 0`, strictly increasing by at least `1` at each step,
and `e r ≤ fl r` (equivalently `2^(e r) < 3^r` for `r ≥ 1`). -/
def IsWord (k : ℕ) (e : ℕ → ℕ) : Prop :=
  e 0 = 0 ∧ (∀ r, e r + 1 ≤ e (r + 1)) ∧ ∀ r, r < k → e r ≤ fl r

lemma word_ge {k : ℕ} {e : ℕ → ℕ} (he : IsWord k e) : ∀ r, r ≤ e r := by
  intro r
  induction r with
  | zero => simp [he.1]
  | succ r ih =>
    have h := he.2.1 r
    omega

lemma word_add_le {k : ℕ} {e : ℕ → ℕ} (he : IsWord k e) :
    ∀ (d r : ℕ), e r + d ≤ e (r + d) := by
  intro d
  induction d with
  | zero => intro r; simp
  | succ d ih =>
    intro r
    have h1 := ih r
    have h2 := he.2.1 (r + d)
    show e r + (d + 1) ≤ e (r + d + 1)
    omega

/-- Scaled prefix excess: `3^k` times `∑_{r<k} (2^(e r) - 2^r) / 3^r`. -/
def excS (k : ℕ) (e : ℕ → ℕ) : ℕ :=
  ∑ r ∈ Finset.range k, 3 ^ (k - r) * (2 ^ (e r) - 2 ^ r)

/-- Scaled prefix deficit: `3^k` times `∑_{r<k} (2^(fl r) - 2^(e r)) / 3^r`. -/
def defS (k : ℕ) (e : ℕ → ℕ) : ℕ :=
  ∑ r ∈ Finset.range k, 3 ^ (k - r) * (2 ^ (fl r) - 2 ^ (e r))

/-- The class `S(e) = (∑_{r<k} 3^(k-1-r) 2^(e r)) mod 2^k`. -/
def Sval (k : ℕ) (e : ℕ → ℕ) : ℕ :=
  (∑ r ∈ Finset.range k, 3 ^ (k - 1 - r) * 2 ^ (e r)) % 2 ^ k

/-- The pattern step `4 * 3^k mod 2^k`. -/
def stepK (k : ℕ) : ℕ := (4 * 3 ^ k) % 2 ^ k

def partialSum (k r : ℕ) (e : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range r, 3 ^ (k - 1 - i) * 2 ^ (e i)

def totalSum (k : ℕ) (e : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, 3 ^ (k - 1 - i) * 2 ^ (e i)

/-- The tail of the total sum from position `r` onward is `2^(e r)` times an odd
number: the first tail term has exact 2-adic valuation `e r` (coefficient `3^(k-1-r)`
is odd) and every later term has strictly larger valuation. -/
lemma tail_factor {k : ℕ} {e : ℕ → ℕ} (he : IsWord k e) {r : ℕ} (hr : r < k) :
    ∃ M : ℕ, (∑ i ∈ Finset.Ico r k, 3 ^ (k - 1 - i) * 2 ^ (e i))
      = 2 ^ (e r) * (3 ^ (k - 1 - r) + 2 * M) := by
  have hsplit : (∑ i ∈ Finset.Ico r k, 3 ^ (k - 1 - i) * 2 ^ (e i))
      = 3 ^ (k - 1 - r) * 2 ^ (e r)
        + ∑ i ∈ Finset.Ico (r + 1) k, 3 ^ (k - 1 - i) * 2 ^ (e i) := by
    have h := Finset.sum_Ico_consecutive (fun i => 3 ^ (k - 1 - i) * 2 ^ (e i))
      (Nat.le_succ r) hr
    have hIco : Finset.Ico r (r + 1) = {r} := by
      ext x
      constructor
      · intro hx
        rw [Finset.mem_Ico] at hx
        simp only [Finset.mem_singleton]
        omega
      · intro hx
        rw [Finset.mem_singleton] at hx
        rw [Finset.mem_Ico]
        omega
    rw [hIco, Finset.sum_singleton] at h
    rw [← h]
  have hterm : ∀ i ∈ Finset.Ico (r + 1) k, 3 ^ (k - 1 - i) * 2 ^ (e i)
      = 2 ^ (e r) * (2 * (3 ^ (k - 1 - i) * 2 ^ (e i - e r - 1))) := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    have hge : e r + (i - r) ≤ e i := by
      have h := word_add_le he (i - r) r
      rwa [Nat.add_sub_cancel' (Nat.le_of_succ_le hi.1)] at h
    have hexp : e i = e r + (1 + (e i - e r - 1)) := by omega
    have h32 : (2 : ℕ) ^ (e i) = 2 ^ (e r) * (2 * 2 ^ (e i - e r - 1)) := by
      conv_lhs => rw [hexp]
      rw [pow_add, pow_add, pow_one]
    rw [h32]; ring
  refine ⟨∑ i ∈ Finset.Ico (r + 1) k, 3 ^ (k - 1 - i) * 2 ^ (e i - e r - 1), ?_⟩
  have hsum : (∑ i ∈ Finset.Ico (r + 1) k, 3 ^ (k - 1 - i) * 2 ^ (e i))
      = 2 ^ (e r) * (2 * ∑ i ∈ Finset.Ico (r + 1) k,
          3 ^ (k - 1 - i) * 2 ^ (e i - e r - 1)) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    exact hterm i hi
  rw [hsplit, hsum]
  ring

/-- **2-adic pruning lemma.** For a word `e` and position `r < k`, the remainder of
the total sum after the partial sum `P_r` is divisible by `2^(e r)` but not by
`2^(e r + 1)`. Hence `e r ≤ v₂(total - P_r)` with equality whenever the remainder is
nonzero: in a search matching a target class modulo `2^k`, `e r` is forced to be
`v₂(target - P_r)` whenever `P_r ≢ target (mod 2^k)`. -/
theorem pruning_forced {k : ℕ} {e : ℕ → ℕ} (he : IsWord k e) {r : ℕ} (hr : r < k) :
    2 ^ (e r) ∣ (totalSum k e - partialSum k r e)
      ∧ ¬ 2 ^ (e r + 1) ∣ (totalSum k e - partialSum k r e) := by
  obtain ⟨M, hM⟩ := tail_factor he hr
  have htot : totalSum k e = partialSum k r e
      + ∑ i ∈ Finset.Ico r k, 3 ^ (k - 1 - i) * 2 ^ (e i) := by
    unfold totalSum partialSum
    rw [← Finset.sum_range_add_sum_Ico _ hr.le]
  have hdiff : totalSum k e - partialSum k r e
      = 2 ^ (e r) * (3 ^ (k - 1 - r) + 2 * M) := by
    rw [htot, hM]
    exact Nat.add_sub_cancel_left _ _
  constructor
  · rw [hdiff]
    exact ⟨3 ^ (k - 1 - r) + 2 * M, rfl⟩
  · rw [hdiff]
    intro hdvd
    obtain ⟨q, hq⟩ := hdvd
    have hpow : (2 : ℕ) ^ (e r + 1) = 2 ^ (e r) * 2 := pow_succ 2 (e r)
    have h2 : (2 : ℕ) ^ (e r) * (3 ^ (k - 1 - r) + 2 * M)
        = 2 ^ (e r) * (2 * q) := by
      rw [hq, hpow]; ring
    have hcancel : 3 ^ (k - 1 - r) + 2 * M = 2 * q :=
      mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) h2
    have hodd : Odd (3 ^ (k - 1 - r) + 2 * M) :=
      (Odd.pow (by norm_num)).add_even ⟨M, by ring⟩
    rw [hcancel] at hodd
    exact (Nat.not_even_iff_odd.mpr hodd) ⟨q, by ring⟩

/-- A pattern triple at scale `k` bounded by `UB`: words `w0, w1, w2` attaining the
classes `S0`, `S0 + 2·step`, `S0 + 3·step (mod 2^k)` with
`excS(w0) + defS(w2) ≤ UB`. -/
def TripleLE (k UB : ℕ) : Prop :=
  ∃ w0 w1 w2 : ℕ → ℕ, ∃ S0 : ℕ,
    IsWord k w0 ∧ IsWord k w1 ∧ IsWord k w2
    ∧ Sval k w0 = S0
    ∧ Sval k w1 = (S0 + 2 * stepK k) % 2 ^ k
    ∧ Sval k w2 = (S0 + 3 * stepK k) % 2 ^ k
    ∧ excS k w0 + defS k w2 ≤ UB

/-- **Completeness of the targeted search.** If every pair of words `(w0, w2)` with
total cost `≤ UB` is accounted for by a candidate triple `(S0, d0, m0)` in the finite
list `C` (same `w0` class, same `w2` class shifted by `3·step`, and `d0, m0` below the
actual deficit/excess), and no candidate's middle class `S0 + 2·step` is attained by
any word, then there is no pattern triple of total cost `≤ UB`; i.e. `B_k > UB`. -/
theorem not_tripleLE_of_certificate {k UB : ℕ} {C : List (ℕ × ℕ × ℕ)}
    (hC : ∀ w0 w2 : ℕ → ℕ, IsWord k w0 → IsWord k w2 → excS k w0 + defS k w2 ≤ UB →
      ∃ S0 d0 m0 : ℕ, (S0, d0, m0) ∈ C ∧ Sval k w0 = S0
        ∧ Sval k w2 = (S0 + 3 * stepK k) % 2 ^ k ∧ d0 ≤ defS k w2 ∧ m0 ≤ excS k w0)
    (hMid : ∀ c ∈ C, ∀ w1 : ℕ → ℕ, IsWord k w1 →
      Sval k w1 ≠ (c.1 + 2 * stepK k) % 2 ^ k) :
    ¬ TripleLE k UB := by
  rintro ⟨w0, w1, w2, S0, hw0, hw1, hw2, hS0, hS1, hS2, hle⟩
  obtain ⟨S0', d0, m0, hmem, hSw0, _hSw2, _hd0, _hm0⟩ := hC w0 w2 hw0 hw2 hle
  have hEq : S0' = S0 := hSw0.symm.trans hS0
  exact hMid (S0', d0, m0) hmem w1 hw1 (by rw [hS1, hEq])

/-- `Δ(s) = S(s) - m(s) - 36` with `S(s) = ∑_{r<s} 2^(fl r)/3^r` and
`m(s) = 3(1 - (2/3)^s)`. -/
def delta (s : ℕ) : ℚ :=
  (∑ r ∈ Finset.range s, (2 : ℚ) ^ (fl r) / 3 ^ r) - 3 * (1 - (2 / 3 : ℚ) ^ s) - 36

/-- The values of `fl r` for `r < 59`, as a table. -/
def flTable : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 4
  | 4 => 6
  | 5 => 7
  | 6 => 9
  | 7 => 11
  | 8 => 12
  | 9 => 14
  | 10 => 15
  | 11 => 17
  | 12 => 19
  | 13 => 20
  | 14 => 22
  | 15 => 23
  | 16 => 25
  | 17 => 26
  | 18 => 28
  | 19 => 30
  | 20 => 31
  | 21 => 33
  | 22 => 34
  | 23 => 36
  | 24 => 38
  | 25 => 39
  | 26 => 41
  | 27 => 42
  | 28 => 44
  | 29 => 45
  | 30 => 47
  | 31 => 49
  | 32 => 50
  | 33 => 52
  | 34 => 53
  | 35 => 55
  | 36 => 57
  | 37 => 58
  | 38 => 60
  | 39 => 61
  | 40 => 63
  | 41 => 64
  | 42 => 66
  | 43 => 68
  | 44 => 69
  | 45 => 71
  | 46 => 72
  | 47 => 74
  | 48 => 76
  | 49 => 77
  | 50 => 79
  | 51 => 80
  | 52 => 82
  | 53 => 84
  | 54 => 85
  | 55 => 87
  | 56 => 88
  | 57 => 90
  | 58 => 91
  | _ => 0

lemma fl_eq_of_bounds {r a : ℕ} (h1 : 2 ^ a ≤ 3 ^ r) (h2 : 3 ^ r < 2 ^ (a + 1)) :
    fl r = a := by
  obtain ⟨h3, h4⟩ := fl_spec r
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hle : 2 ^ (fl r + 1) ≤ 2 ^ a :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    omega
  · have hle : 2 ^ (a + 1) ≤ 2 ^ (fl r) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    omega

set_option maxHeartbeats 1600000 in
lemma fl_eq_flTable {r : ℕ} (hr : r < 59) : fl r = flTable r := by
  interval_cases r <;> apply fl_eq_of_bounds <;> norm_num [flTable]

set_option maxHeartbeats 6400000 in
/-- `Δ(59) = 3.898721209813… < 3.90`, exactly. -/
theorem delta59_lt : delta 59 < 39 / 10 := by
  unfold delta
  have hsum : (∑ r ∈ Finset.range 59, (2 : ℚ) ^ (fl r) / 3 ^ r)
      = ∑ r ∈ Finset.range 59, (2 : ℚ) ^ (flTable r) / 3 ^ r := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [fl_eq_flTable (Finset.mem_range.mp hr)]
  rw [hsum]
  norm_num [Finset.sum_range_succ, flTable]

/-- `UB39 = ⌊3.90 · 3^39⌋`, the scaled bound for the `k = 39` certificate. -/
def UB39 : ℕ := 15804965096774007441

theorem UB39_le : (UB39 : ℚ) ≤ 39 / 10 * 3 ^ 39 := by norm_num [UB39]

/-- The 84 candidate triples `(S0, deficit, emin)` at `k = 39` with
`emin + deficit ≤ UB39`, from the exact targeted enumeration
(17,913,284 `w2` leaves, 584,904 distinct `S0` classes; none of the 84 middle
classes attained). -/
def C39 : List (ℕ × ℕ × ℕ) := [
    (5817335443, 9204059639753101152, 6146645147063456664),
    (15183595155, 8829181122164094816, 5059865342280067992),
    (36815718035, 9715957526034184032, 5634747260782373784),
    (36892676755, 8618348602899174240, 5270697861544988568),
    (48828204691, 8103034954944673632, 6370337068476394392),
    (55491515027, 6284062821345842016, 8184242652494434200),
    (56253277843, 9995910720339318624, 5354794066477239192),
    (58127238803, 6830176495059662688, 5888530001570425752),
    (58524799635, 9505125006769263456, 5845579780047294360),
    (70537286291, 7892202435679753056, 6581169587741314968),
    (73666610835, 9862959921091901280, 4805187288654801816),
    (73963464339, 8541515718649452384, 5347530745794710424),
    (79836320403, 6619343975794742112, 6099362520835346328),
    (87331915411, 6381541028696749920, 8086764445143526296),
    (95375692435, 9652127401826980704, 5016019807919722392),
    (103864092307, 9438317994491901792, 5912386792324656024),
    (109040997011, 6170708509431829344, 8297596964408446872),
    (125573173907, 9227485475226981216, 6123219311589576600),
    (130669823635, 10086143568090560352, 5264561218725997464),
    (136071825043, 7939064524163577696, 5949981940280585112),
    (152378905235, 9875311048825639776, 5475393737990918040),
    (157780906643, 7728232004898657120, 6160814459545505688),
    (159143487123, 7057115391983884128, 7411190081856392088),
    (159654867603, 4562497779619001184, 9326548684825161624),
    (172910554771, 8417927566067089248, 6050377907773186968),
    (186267158163, 6130936193397618528, 6587770303232469912),
    (186982286995, 10308255193324386144, 5042449593492171672),
    (192774778515, 10289880687379332960, 4378266522367370136),
    (202561650323, 6635450353454042976, 7832855120386233240),
    (204692473491, 8853860191634519904, 5035186272809642904),
    (206850862739, 9997388012174294880, 4670759197572408216),
    (207425983123, 5891183771193889632, 8577121702646386584),
    (207976239763, 5920103674132697952, 6798602822497390488),
    (208691368595, 10097422674059465568, 5253282112757092248),
    (226401555091, 8643027672369599328, 5246018792074563480),
    (229925930643, 8309250566219954016, 5579795898224208792),
    (233560032915, 7147348239735125856, 7320957234105150360),
    (236704322195, 7373598036484608864, 6515448427959553944),
    (244404668051, 9813601782151051104, 4854545427595651992),
    (245762156179, 10020589789809743712, 5330114997006814104),
    (251635012243, 8098418046955033440, 5790628417489129368),
    (255269114515, 6936515720470205280, 7531789753370070936),
    (266113749651, 9602769262886130528, 5065377946860572568),
    (289872496275, 7369459864968951648, 7098845608871324568),
    (298271608467, 8980147617440210784, 4908898847003952024),
    (300608407187, 6869708708192843616, 7598596765647432600),
    (311077955219, 6664236341831931744, 7804069132008344472),
    (311581577875, 7158627345704031072, 7309678128136245144),
    (322317488787, 6658876188927923040, 7809429284912353176),
    (331453559443, 6041571850779292512, 9309132936037265304),
    (354496118419, 6242571303302090592, 8225734170538185624),
    (358065850003, 7610010264557909856, 6279036199886252952),
    (366756447891, 6949915683971725152, 7518389789868551064),
    (376491165331, 10332934262794811232, 5017770524021746584),
    (376589993619, 8432089214550341472, 6041282808870726552),
    (379774931603, 7399177745292989280, 6489868719151173528),
    (383774457491, 7724985568592809824, 6164060895851352984),
    (385494501011, 6754469189583173472, 7713836284257102744),
    (388465529491, 6739083164706804576, 7729222309133471640),
    (398200246931, 10122101743529890656, 5228603043286667160),
    (398299075219, 8221256695285420896, 6252115328135647128),
    (407203582611, 6543636670318252896, 7924668803522023320),
    (408503014035, 8852672107644900192, 6498032679171657624),
    (414772840083, 8236883454873892704, 5652163009570270104),
    (434210399891, 8516836649179027296, 5372209815265135512),
    (436481921683, 8026050935608972128, 5862995528835190680),
    (441806964371, 6976580814816999264, 7491724659023276952),
    (452542875283, 6476829658040891232, 7991475815799384984),
    (463516045971, 6765748295552078688, 7702557178288197528),
    (470070300307, 10459221688600502112, 4891483098216055704),
    (470444099219, 8802275256606717792, 5671096766814350232),
    (474251956883, 6265997138775970656, 8202308335064305560),
    (481821214355, 7959243923331610464, 5929802541112552344),
    (485153261203, 6774420078848702304, 7693885394991573912),
    (492153180819, 8591442737341797216, 5881929286079270808),
    (492693415571, 9550615448106833760, 5117531761639869336),
    (503530295955, 7748411404066689888, 6140635060377472920),
    (506862342803, 6563587559583781728, 7904717914256494488),
    (508626945683, 8607069496930269024, 5281976967513893784),
    (514028947091, 6459990453003286368, 6258716043626802072),
    (518690915987, 6557036633819772768, 7911268840020503448),
    (530336027283, 8396236977665348448, 5492809486778814360),
    (535738028691, 6249157933738365792, 6469548562891722648),
    (540399997587, 6346204114554852192, 8122101359285424024)
  ]

theorem C39_totals_le : ∀ c ∈ C39, c.2.1 + c.2.2 ≤ UB39 := by decide

/-- **The `k = 39` certificate.** Conditional on the two finite computational facts
recorded in the accompanying findings note — completeness of the candidate list
`C39` (hypothesis `hC`) and unattainment of every candidate middle class
(hypothesis `hMid`) — there is no pattern triple at `k = 39` of scaled total cost
`≤ ⌊3.90 · 3^39⌋`; i.e. `B_39 > 3.90 > Δ(59)`. -/
theorem b39_no_triple
    (hC : ∀ w0 w2 : ℕ → ℕ, IsWord 39 w0 → IsWord 39 w2 →
      excS 39 w0 + defS 39 w2 ≤ UB39 →
      ∃ S0 d0 m0 : ℕ, (S0, d0, m0) ∈ C39 ∧ Sval 39 w0 = S0
        ∧ Sval 39 w2 = (S0 + 3 * stepK 39) % 2 ^ 39
        ∧ d0 ≤ defS 39 w2 ∧ m0 ≤ excS 39 w0)
    (hMid : ∀ c ∈ C39, ∀ w1 : ℕ → ℕ, IsWord 39 w1 →
      Sval 39 w1 ≠ (c.1 + 2 * stepK 39) % 2 ^ 39) :
    ¬ TripleLE 39 UB39 :=
  not_tripleLE_of_certificate hC hMid

end CollatzConjecture.BkTargetedSearch
