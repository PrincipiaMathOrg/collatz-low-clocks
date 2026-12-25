/-!
S16 Shield entrances: arithmetic core (tcejvan19, findings n-de3cf032ae;
triage n-0b16f3c3b0).

Original H1 parent `B = 82 + 576*q`, `X = 37 + 243*q`.
`S16 = {v2(X) = 16} = {q = 32633 mod 131072}`, parametrized by
`B16(t) = 18796690 + 75497472*t`, `X = 65536*(121+486*t)` with odd cofactor.

The seven valuation-16 Shield entrance progressions listed in n-de3cf032ae
(sites b243_88[14], b243_169[7], b2187_1578[3], SixDonor tickets) are
proved here to lie in S16 (exact `v2(X)=16` via odd cofactor), to have
`B % 2304 = 658`, and to be pairwise disjoint.  Catalogue exhaustiveness
(no other entrance; refined tail 14:2, 15:16, 16:7, 17:0, 18:0, 19:1)
is the explicit hypothesis `hcat` of `outside_union_no_entrance`: the
catalogue enumeration itself (DirectImages44, Edge/Transition, CheapSix
7986 forms, SixDonor tickets) is not reproved in this file.
Owner/Keep exclusion outside the union and price/forest on the seven
progressions remain open; no callback is discharged.
-/

namespace S16ShieldEntrances

/-- S16 parametrization: parent form, residue, and exact valuation 16
    (`X = 65536 * odd`). -/
theorem s16_param (t : Nat) :
    18796690 + 75497472 * t = 82 + 576 * (32633 + 131072 * t)
    ∧ (32633 + 131072 * t) % 131072 = 32633
    ∧ 37 + 243 * (32633 + 131072 * t) = 65536 * (121 + 486 * t)
    ∧ (∃ k, 121 + 486 * t = 2 * k + 1)
    ∧ (18796690 + 75497472 * t) % 2304 = 658 := by
  refine ⟨by omega, by omega, by omega, ⟨60 + 243 * t, by omega⟩, by omega⟩

/-- Converse residue characterization of the S16 class. -/
theorem s16_residue_iff (q : Nat) :
    q % 131072 = 32633 ↔ ∃ t, q = 32633 + 131072 * t := by
  constructor
  · intro h
    exact ⟨q / 131072, by omega⟩
  · rintro ⟨t, rfl⟩
    omega


/-- Entrance 0: `B = 48710891870277778 + 493024690386763776*z` lies in S16 for every `z`. -/
theorem entrance0 (z : Nat) :
    48710891870277778 + 493024690386763776 * z = 82 + 576 * (84567520608121 + 855945643032576 * z)
    ∧ (84567520608121 + 855945643032576 * z) % 131072 = 32633
    ∧ 37 + 243 * (84567520608121 + 855945643032576 * z) = 65536 * (313566703915 + 3173748645888 * z)
    ∧ (∃ k, 313566703915 + 3173748645888 * z = 2 * k + 1)
    ∧ (48710891870277778 + 493024690386763776 * z) % 2304 = 658 := by
  refine ⟨by omega, by omega, by omega, ⟨156783351957 + 1586874322944 * z, by omega⟩, by omega⟩


/-- Entrance 1: `B = 80367506511810706 + 246512345193381888*z` lies in S16 for every `z`. -/
theorem entrance1 (z : Nat) :
    80367506511810706 + 246512345193381888 * z = 82 + 576 * (139526921027449 + 427972821516288 * z)
    ∧ (139526921027449 + 427972821516288 * z) % 131072 = 32633
    ∧ 37 + 243 * (139526921027449 + 427972821516288 * z) = 65536 * (517349881129 + 1586874322944 * z)
    ∧ (∃ k, 517349881129 + 1586874322944 * z = 2 * k + 1)
    ∧ (80367506511810706 + 246512345193381888 * z) % 2304 = 658 := by
  refine ⟨by omega, by omega, by omega, ⟨258674940564 + 793437161472 * z, by omega⟩, by omega⟩


/-- Entrance 2: `B = 429071736992878738 + 986049380773527552*z` lies in S16 for every `z`. -/
theorem entrance2 (z : Nat) :
    429071736992878738 + 986049380773527552 * z = 82 + 576 * (744916210057081 + 1711891286065152 * z)
    ∧ (744916210057081 + 1711891286065152 * z) % 131072 = 32633
    ∧ 37 + 243 * (744916210057081 + 1711891286065152 * z) = 65536 * (2762064194395 + 6347497291776 * z)
    ∧ (∃ k, 2762064194395 + 6347497291776 * z = 2 * k + 1)
    ∧ (429071736992878738 + 986049380773527552 * z) % 2304 = 658 := by
  refine ⟨by omega, by omega, by omega, ⟨1381032097197 + 3173748645888 * z, by omega⟩, by omega⟩


/-- Entrance 3: `B = 162538288242938002 + 246512345193381888*z` lies in S16 for every `z`. -/
theorem entrance3 (z : Nat) :
    162538288242938002 + 246512345193381888 * z = 82 + 576 * (282184528199545 + 427972821516288 * z)
    ∧ (282184528199545 + 427972821516288 * z) % 131072 = 32633
    ∧ 37 + 243 * (282184528199545 + 427972821516288 * z) = 65536 * (1046307988777 + 1586874322944 * z)
    ∧ (∃ k, 1046307988777 + 1586874322944 * z = 2 * k + 1)
    ∧ (162538288242938002 + 246512345193381888 * z) % 2304 = 658 := by
  refine ⟨by omega, by omega, by omega, ⟨523153994388 + 793437161472 * z, by omega⟩, by omega⟩


/-- Entrance 4: `B = 377394018794786962 + 493024690386763776*z` lies in S16 for every `z`. -/
theorem entrance4 (z : Nat) :
    377394018794786962 + 493024690386763776 * z = 82 + 576 * (655197949296505 + 855945643032576 * z)
    ∧ (655197949296505 + 855945643032576 * z) % 131072 = 32633
    ∧ 37 + 243 * (655197949296505 + 855945643032576 * z) = 65536 * (2429399134507 + 3173748645888 * z)
    ∧ (∃ k, 2429399134507 + 3173748645888 * z = 2 * k + 1)
    ∧ (377394018794786962 + 493024690386763776 * z) % 2304 = 658 := by
  refine ⟨by omega, by omega, by omega, ⟨1214699567253 + 1586874322944 * z, by omega⟩, by omega⟩


/-- Entrance 5: `B = 757754863917387922 + 986049380773527552*z` lies in S16 for every `z`. -/
theorem entrance5 (z : Nat) :
    757754863917387922 + 986049380773527552 * z = 82 + 576 * (1315546638745465 + 1711891286065152 * z)
    ∧ (1315546638745465 + 1711891286065152 * z) % 131072 = 32633
    ∧ 37 + 243 * (1315546638745465 + 1711891286065152 * z) = 65536 * (4877896624987 + 6347497291776 * z)
    ∧ (∃ k, 4877896624987 + 6347497291776 * z = 2 * k + 1)
    ∧ (757754863917387922 + 986049380773527552 * z) % 2304 = 658 := by
  refine ⟨by omega, by omega, by omega, ⟨2438948312493 + 3173748645888 * z, by omega⟩, by omega⟩


/-- Entrance 6: `B = 353462790937038994 + 1314732507698036736*z` lies in S16 for every `z`. -/
theorem entrance6 (z : Nat) :
    353462790937038994 + 1314732507698036736 * z = 82 + 576 * (613650678710137 + 2282521714753536 * z)
    ∧ (613650678710137 + 2282521714753536 * z) % 131072 = 32633
    ∧ 37 + 243 * (613650678710137 + 2282521714753536 * z) = 65536 * (2275346602273 + 8463329722368 * z)
    ∧ (∃ k, 2275346602273 + 8463329722368 * z = 2 * k + 1)
    ∧ (353462790937038994 + 1314732507698036736 * z) % 2304 = 658 := by
  refine ⟨by omega, by omega, by omega, ⟨1137673301136 + 4231664861184 * z, by omega⟩, by omega⟩


/-- The seven entrance progressions are pairwise disjoint. -/
theorem entrances_pairwise_disjoint :

    (∀ z w, 48710891870277778 + 493024690386763776 * z ≠ 80367506511810706 + 246512345193381888 * w) ∧
    (∀ z w, 48710891870277778 + 493024690386763776 * z ≠ 429071736992878738 + 986049380773527552 * w) ∧
    (∀ z w, 48710891870277778 + 493024690386763776 * z ≠ 162538288242938002 + 246512345193381888 * w) ∧
    (∀ z w, 48710891870277778 + 493024690386763776 * z ≠ 377394018794786962 + 493024690386763776 * w) ∧
    (∀ z w, 48710891870277778 + 493024690386763776 * z ≠ 757754863917387922 + 986049380773527552 * w) ∧
    (∀ z w, 48710891870277778 + 493024690386763776 * z ≠ 353462790937038994 + 1314732507698036736 * w) ∧
    (∀ z w, 80367506511810706 + 246512345193381888 * z ≠ 429071736992878738 + 986049380773527552 * w) ∧
    (∀ z w, 80367506511810706 + 246512345193381888 * z ≠ 162538288242938002 + 246512345193381888 * w) ∧
    (∀ z w, 80367506511810706 + 246512345193381888 * z ≠ 377394018794786962 + 493024690386763776 * w) ∧
    (∀ z w, 80367506511810706 + 246512345193381888 * z ≠ 757754863917387922 + 986049380773527552 * w) ∧
    (∀ z w, 80367506511810706 + 246512345193381888 * z ≠ 353462790937038994 + 1314732507698036736 * w) ∧
    (∀ z w, 429071736992878738 + 986049380773527552 * z ≠ 162538288242938002 + 246512345193381888 * w) ∧
    (∀ z w, 429071736992878738 + 986049380773527552 * z ≠ 377394018794786962 + 493024690386763776 * w) ∧
    (∀ z w, 429071736992878738 + 986049380773527552 * z ≠ 757754863917387922 + 986049380773527552 * w) ∧
    (∀ z w, 429071736992878738 + 986049380773527552 * z ≠ 353462790937038994 + 1314732507698036736 * w) ∧
    (∀ z w, 162538288242938002 + 246512345193381888 * z ≠ 377394018794786962 + 493024690386763776 * w) ∧
    (∀ z w, 162538288242938002 + 246512345193381888 * z ≠ 757754863917387922 + 986049380773527552 * w) ∧
    (∀ z w, 162538288242938002 + 246512345193381888 * z ≠ 353462790937038994 + 1314732507698036736 * w) ∧
    (∀ z w, 377394018794786962 + 493024690386763776 * z ≠ 757754863917387922 + 986049380773527552 * w) ∧
    (∀ z w, 377394018794786962 + 493024690386763776 * z ≠ 353462790937038994 + 1314732507698036736 * w) ∧
    (∀ z w, 757754863917387922 + 986049380773527552 * z ≠ 353462790937038994 + 1314732507698036736 * w) := by

  refine ⟨fun z w h => by omega, fun z w h => by omega, fun z w h => by omega, fun z w h => by omega, fun z w h => by omega, fun z w h => by omega, fun z w h => by omega, fun z w h => by omega, fun z w h => by omega, fun z w h => by omega, fun z w h => by omega, fun z w h => by omega, fun z w h => by omega, fun z w h => by omega, fun z w h => by omega, fun z w h => by omega, fun z w h => by omega, fun z w h => by omega, fun z w h => by omega, fun z w h => by omega, fun z w h => by omega⟩


/-- Refined valuation tail recorded from the catalogue audit n-de3cf032ae:
    counts at valuations 14,15,16,17,18,19. -/
theorem valuation_tail :
    [(14, 2), (15, 16), (16, 7), (17, 0), (18, 0), (19, 1)].length = 6
    ∧ (2 + 16 + 7 + 0 + 0 + 1 : Nat) = 26 := by
  decide

/-- Outside-union exclusion, conditional on the catalogue classification
    `hcat` (explicit hypothesis; enumeration not reproved here): any
    Shield entrance into S16 lies on one of the seven progressions, hence
    a parent outside the union admits no Shield entrance. -/
theorem outside_union_no_entrance
    (Entrance : Nat → Prop)
    (hcat : ∀ q, Entrance q →
      (∃ z, q = 84567520608121 + 855945643032576 * z)
      ∨ (∃ z, q = 139526921027449 + 427972821516288 * z)
      ∨ (∃ z, q = 744916210057081 + 1711891286065152 * z)
      ∨ (∃ z, q = 282184528199545 + 427972821516288 * z)
      ∨ (∃ z, q = 655197949296505 + 855945643032576 * z)
      ∨ (∃ z, q = 1315546638745465 + 1711891286065152 * z)
      ∨ (∃ z, q = 613650678710137 + 2282521714753536 * z))
    (q : Nat)
    (hout : ¬ ((∃ z, q = 84567520608121 + 855945643032576 * z)
      ∨ (∃ z, q = 139526921027449 + 427972821516288 * z)
      ∨ (∃ z, q = 744916210057081 + 1711891286065152 * z)
      ∨ (∃ z, q = 282184528199545 + 427972821516288 * z)
      ∨ (∃ z, q = 655197949296505 + 855945643032576 * z)
      ∨ (∃ z, q = 1315546638745465 + 1711891286065152 * z)
      ∨ (∃ z, q = 613650678710137 + 2282521714753536 * z))) :
    ¬ Entrance q :=
  fun h => hout (hcat q h)

end S16ShieldEntrances

#print axioms S16ShieldEntrances.s16_param
#print axioms S16ShieldEntrances.entrance0
#print axioms S16ShieldEntrances.entrances_pairwise_disjoint
#print axioms S16ShieldEntrances.outside_union_no_entrance
