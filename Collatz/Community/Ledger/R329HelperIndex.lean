/- R329 helper index: 1885 used helpers concatenated from the
   ten arithmetic chunks; helperAt/endsAt by compact index; endsAtFast
   chunk-matched stored-endpoint lookup for cover tables.
   No callback discharged alone. -/
import Collatz.Community.Ledger.R329Helpers01
import Collatz.Community.Ledger.R329Helpers02
import Collatz.Community.Ledger.R329Helpers03
import Collatz.Community.Ledger.R329Helpers04
import Collatz.Community.Ledger.R329Helpers05
import Collatz.Community.Ledger.R329Helpers06
import Collatz.Community.Ledger.R329Helpers07
import Collatz.Community.Ledger.R329Helpers08
import Collatz.Community.Ledger.R329Helpers09
import Collatz.Community.Ledger.R329Helpers10

namespace R329Forest

def helperRows : List (Nat × Form × Nat × (Form × Form)) :=
  helperRows01 ++
  helperRows02 ++
  helperRows03 ++
  helperRows04 ++
  helperRows05 ++
  helperRows06 ++
  helperRows07 ++
  helperRows08 ++
  helperRows09 ++
  helperRows10

def helpers : List Form := helperRows.map (fun row => row.2.1)

def helperAt (j : Int) : Form := helpers.getD (j.natAbs - 1) (0, 0)

def endsAt (j : Int) : Form × Form :=
  (runFull 128 (helperAt j), runFull 128 (up (helperAt j)))

theorem endsAt_natAbs (j : Int) : endsAt j = endsAt (j.natAbs : Int) := by
  unfold endsAt helperAt
  rw [Int.natAbs_natCast]

theorem helperRows_length : helperRows.length = 1885 := by
  simp only [helperRows, List.length_append, helperRows01_length, helperRows02_length, helperRows03_length, helperRows04_length, helperRows05_length, helperRows06_length, helperRows07_length, helperRows08_length, helperRows09_length, helperRows10_length]

theorem helpers_length : helpers.length = 1885 := by
  simp [helpers, helperRows_length]

theorem rows_cert :
    (helperRows.all fun row =>
      helperCert row.2.1 &&
      receiptOk row.2.1 (refsData.getD row.2.2.1 defaultRef) &&
      decide (row.2.2.2 =
        (runFull 128 row.2.1, runFull 128 (up row.2.1))) &&
      decide (row.2.2.2.1.2 % 2 = 1 ∧ row.2.2.2.2.2 % 2 = 1) &&
      decide (row.2.2.1 < 345)) = true := by
  simp only [helperRows, List.all_append, Bool.and_eq_true, helperRows01_cert, helperRows02_cert, helperRows03_cert, helperRows04_cert, helperRows05_cert, helperRows06_cert, helperRows07_cert, helperRows08_cert, helperRows09_cert, helperRows10_cert,
    and_self]

theorem row_cert_of_mem {row : Nat × Form × Nat × (Form × Form)}
    (hrow : row ∈ helperRows) :
    helperCert row.2.1 = true ∧
    receiptOk row.2.1 (refsData.getD row.2.2.1 defaultRef) = true ∧
    row.2.2.2 = (runFull 128 row.2.1, runFull 128 (up row.2.1)) ∧
    row.2.2.2.1.2 % 2 = 1 ∧ row.2.2.2.2.2 % 2 = 1 ∧
    row.2.2.1 < 345 := by
  have h := List.all_eq_true.mp rows_cert row hrow
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2.1, h.1.2.2, h.2⟩

theorem helperOK_of_mem {f : Form} (hf : f ∈ helpers) : HelperOK f := by
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hf
  exact helperOK_of_cert (row_cert_of_mem hrow).1

theorem receiptOk_of_mem {row : Nat × Form × Nat × (Form × Form)}
    (hrow : row ∈ helperRows) :
    receiptOk row.2.1 (refsData.getD row.2.2.1 defaultRef) = true :=
  (row_cert_of_mem hrow).2.1

theorem helperAt_mem {j : Int} (hj : 1 ≤ j.natAbs ∧ j.natAbs ≤ 1885) :
    helperAt j ∈ helpers := by
  unfold helperAt
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [helpers_length]; omega)]
  exact List.getElem_mem _

theorem helperAt_endsOdd {j : Int}
    (hj : 1 ≤ j.natAbs ∧ j.natAbs ≤ 1885) :
    (runFull 128 (helperAt j)).2 % 2 = 1 ∧
    (runFull 128 (up (helperAt j))).2 % 2 = 1 := by
  obtain ⟨row, hrowdef⟩ : ∃ row, row =
      helperRows.getD (j.natAbs - 1) (0, (0, 0), 0, ((0, 0), (0, 0))) :=
    ⟨_, rfl⟩
  have hrowmem : row ∈ helperRows := by
    rw [hrowdef, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [helperRows_length]; omega)]
    exact List.getElem_mem _
  have hhelper : helperAt j = row.2.1 := by
    have h1 : helperAt j = helpers[j.natAbs - 1]'(by
        rw [helpers_length]; omega) := by
      unfold helperAt
      exact (List.getElem_eq_getD (0, 0)).symm
    have h2 : row = helperRows[j.natAbs - 1]'(by
        rw [helperRows_length]; omega) := by
      rw [hrowdef]
      exact (List.getElem_eq_getD (0, (0, 0), 0, ((0, 0), (0, 0)))).symm
    rw [h1, h2]
    unfold helpers
    rw [List.getElem_map]
  have hcert := row_cert_of_mem hrowmem
  have he1 : row.2.2.2.1 = runFull 128 row.2.1 :=
    congrArg Prod.fst hcert.2.2.1
  have he2 : row.2.2.2.2 = runFull 128 (up row.2.1) :=
    congrArg Prod.snd hcert.2.2.1
  constructor
  · rw [hhelper, ← he1]
    exact hcert.2.2.2.1
  · rw [hhelper, ← he2]
    exact hcert.2.2.2.2.1

/- Fast endpoint lookup for cover table discharge: chunk-matched
   row lookup (<=189-row sublist) returning the stored normalized
   endpoint pair, avoiding helperAt list-map traversal over 1885
   rows plus two runFull 128 evaluations per table row.  Proved
   equal to endsAt on valid indices; statements unchanged. -/
def defaultRow : Nat × Form × Nat × (Form × Form) :=
  (0, (0, 0), 0, ((0, 0), (0, 0)))

theorem getD_append_left {α : Type} (l r : List α) (i : Nat) (d : α)
    (h : i < l.length) : (l ++ r).getD i d = l.getD i d := by
  unfold List.getD
  rw [List.getElem?_append_left h]

theorem getD_append_right {α : Type} (l r : List α) (i : Nat) (d : α)
    (h : l.length ≤ i) : (l ++ r).getD i d = r.getD (i - l.length) d := by
  unfold List.getD
  rw [List.getElem?_append_right h]

def rowAtFast (j : Int) : Nat × Form × Nat × (Form × Form) :=
  if j.natAbs - 1 < 189 then helperRows01.getD (j.natAbs - 1) defaultRow else
  if j.natAbs - 1 < 378 then helperRows02.getD (j.natAbs - 1 - 189) defaultRow else
  if j.natAbs - 1 < 567 then helperRows03.getD (j.natAbs - 1 - 378) defaultRow else
  if j.natAbs - 1 < 756 then helperRows04.getD (j.natAbs - 1 - 567) defaultRow else
  if j.natAbs - 1 < 945 then helperRows05.getD (j.natAbs - 1 - 756) defaultRow else
  if j.natAbs - 1 < 1134 then helperRows06.getD (j.natAbs - 1 - 945) defaultRow else
  if j.natAbs - 1 < 1323 then helperRows07.getD (j.natAbs - 1 - 1134) defaultRow else
  if j.natAbs - 1 < 1512 then helperRows08.getD (j.natAbs - 1 - 1323) defaultRow else
  if j.natAbs - 1 < 1701 then helperRows09.getD (j.natAbs - 1 - 1512) defaultRow else
  helperRows10.getD (j.natAbs - 1 - 1701) defaultRow

def endsAtFast (j : Int) : Form × Form := (rowAtFast j).2.2.2

theorem rowAtFast_eq_getD {j : Int}
    (hj : 1 ≤ j.natAbs ∧ j.natAbs ≤ 1885) :
    rowAtFast j = helperRows.getD (j.natAbs - 1) defaultRow := by
  unfold rowAtFast helperRows
  simp only [List.append_assoc]
  by_cases h1 : j.natAbs - 1 < 189
  · rw [ite_eq_left h1,
      getD_append_left helperRows01 (helperRows02 ++ (helperRows03 ++ (helperRows04 ++ (helperRows05 ++ (helperRows06 ++ (helperRows07 ++ (helperRows08 ++ (helperRows09 ++ (helperRows10))))))))) _ _ (by rw [helperRows01_length]; omega)]
  ·
    by_cases h2 : j.natAbs - 1 < 378
    · rw [ite_eq_right h1,
        ite_eq_left h2,
        getD_append_right helperRows01 (helperRows02 ++ (helperRows03 ++ (helperRows04 ++ (helperRows05 ++ (helperRows06 ++ (helperRows07 ++ (helperRows08 ++ (helperRows09 ++ (helperRows10))))))))) _ _ (by rw [helperRows01_length]; omega),
        helperRows01_length,
        getD_append_left helperRows02 (helperRows03 ++ (helperRows04 ++ (helperRows05 ++ (helperRows06 ++ (helperRows07 ++ (helperRows08 ++ (helperRows09 ++ (helperRows10)))))))) _ _ (by rw [helperRows02_length]; omega)]
    ·
      by_cases h3 : j.natAbs - 1 < 567
      · rw [ite_eq_right h1,
          ite_eq_right h2,
          ite_eq_left h3,
          getD_append_right helperRows01 (helperRows02 ++ (helperRows03 ++ (helperRows04 ++ (helperRows05 ++ (helperRows06 ++ (helperRows07 ++ (helperRows08 ++ (helperRows09 ++ (helperRows10))))))))) _ _ (by rw [helperRows01_length]; omega),
          helperRows01_length,
          getD_append_right helperRows02 (helperRows03 ++ (helperRows04 ++ (helperRows05 ++ (helperRows06 ++ (helperRows07 ++ (helperRows08 ++ (helperRows09 ++ (helperRows10)))))))) _ _ (by rw [helperRows02_length]; omega),
          helperRows02_length,
          getD_append_left helperRows03 (helperRows04 ++ (helperRows05 ++ (helperRows06 ++ (helperRows07 ++ (helperRows08 ++ (helperRows09 ++ (helperRows10))))))) _ _ (by rw [helperRows03_length]; omega)]
        rw [show j.natAbs - 1 - 378 = j.natAbs - 1 - 189 - 189 by omega]
      ·
        by_cases h4 : j.natAbs - 1 < 756
        · rw [ite_eq_right h1,
            ite_eq_right h2,
            ite_eq_right h3,
            ite_eq_left h4,
            getD_append_right helperRows01 (helperRows02 ++ (helperRows03 ++ (helperRows04 ++ (helperRows05 ++ (helperRows06 ++ (helperRows07 ++ (helperRows08 ++ (helperRows09 ++ (helperRows10))))))))) _ _ (by rw [helperRows01_length]; omega),
            helperRows01_length,
            getD_append_right helperRows02 (helperRows03 ++ (helperRows04 ++ (helperRows05 ++ (helperRows06 ++ (helperRows07 ++ (helperRows08 ++ (helperRows09 ++ (helperRows10)))))))) _ _ (by rw [helperRows02_length]; omega),
            helperRows02_length,
            getD_append_right helperRows03 (helperRows04 ++ (helperRows05 ++ (helperRows06 ++ (helperRows07 ++ (helperRows08 ++ (helperRows09 ++ (helperRows10))))))) _ _ (by rw [helperRows03_length]; omega),
            helperRows03_length,
            getD_append_left helperRows04 (helperRows05 ++ (helperRows06 ++ (helperRows07 ++ (helperRows08 ++ (helperRows09 ++ (helperRows10)))))) _ _ (by rw [helperRows04_length]; omega)]
          rw [show j.natAbs - 1 - 567 = j.natAbs - 1 - 189 - 189 - 189 by omega]
        ·
          by_cases h5 : j.natAbs - 1 < 945
          · rw [ite_eq_right h1,
              ite_eq_right h2,
              ite_eq_right h3,
              ite_eq_right h4,
              ite_eq_left h5,
              getD_append_right helperRows01 (helperRows02 ++ (helperRows03 ++ (helperRows04 ++ (helperRows05 ++ (helperRows06 ++ (helperRows07 ++ (helperRows08 ++ (helperRows09 ++ (helperRows10))))))))) _ _ (by rw [helperRows01_length]; omega),
              helperRows01_length,
              getD_append_right helperRows02 (helperRows03 ++ (helperRows04 ++ (helperRows05 ++ (helperRows06 ++ (helperRows07 ++ (helperRows08 ++ (helperRows09 ++ (helperRows10)))))))) _ _ (by rw [helperRows02_length]; omega),
              helperRows02_length,
              getD_append_right helperRows03 (helperRows04 ++ (helperRows05 ++ (helperRows06 ++ (helperRows07 ++ (helperRows08 ++ (helperRows09 ++ (helperRows10))))))) _ _ (by rw [helperRows03_length]; omega),
              helperRows03_length,
              getD_append_right helperRows04 (helperRows05 ++ (helperRows06 ++ (helperRows07 ++ (helperRows08 ++ (helperRows09 ++ (helperRows10)))))) _ _ (by rw [helperRows04_length]; omega),
              helperRows04_length,
              getD_append_left helperRows05 (helperRows06 ++ (helperRows07 ++ (helperRows08 ++ (helperRows09 ++ (helperRows10))))) _ _ (by rw [helperRows05_length]; omega)]
            rw [show j.natAbs - 1 - 756 = j.natAbs - 1 - 189 - 189 - 189 - 189 by omega]
          ·
            by_cases h6 : j.natAbs - 1 < 1134
            · rw [ite_eq_right h1,
                ite_eq_right h2,
                ite_eq_right h3,
                ite_eq_right h4,
                ite_eq_right h5,
                ite_eq_left h6,
                getD_append_right helperRows01 (helperRows02 ++ (helperRows03 ++ (helperRows04 ++ (helperRows05 ++ (helperRows06 ++ (helperRows07 ++ (helperRows08 ++ (helperRows09 ++ (helperRows10))))))))) _ _ (by rw [helperRows01_length]; omega),
                helperRows01_length,
                getD_append_right helperRows02 (helperRows03 ++ (helperRows04 ++ (helperRows05 ++ (helperRows06 ++ (helperRows07 ++ (helperRows08 ++ (helperRows09 ++ (helperRows10)))))))) _ _ (by rw [helperRows02_length]; omega),
                helperRows02_length,
                getD_append_right helperRows03 (helperRows04 ++ (helperRows05 ++ (helperRows06 ++ (helperRows07 ++ (helperRows08 ++ (helperRows09 ++ (helperRows10))))))) _ _ (by rw [helperRows03_length]; omega),
                helperRows03_length,
                getD_append_right helperRows04 (helperRows05 ++ (helperRows06 ++ (helperRows07 ++ (helperRows08 ++ (helperRows09 ++ (helperRows10)))))) _ _ (by rw [helperRows04_length]; omega),
                helperRows04_length,
                getD_append_right helperRows05 (helperRows06 ++ (helperRows07 ++ (helperRows08 ++ (helperRows09 ++ (helperRows10))))) _ _ (by rw [helperRows05_length]; omega),
                helperRows05_length,
                getD_append_left helperRows06 (helperRows07 ++ (helperRows08 ++ (helperRows09 ++ (helperRows10)))) _ _ (by rw [helperRows06_length]; omega)]
              rw [show j.natAbs - 1 - 945 = j.natAbs - 1 - 189 - 189 - 189 - 189 - 189 by omega]
            ·
              by_cases h7 : j.natAbs - 1 < 1323
              · rw [ite_eq_right h1,
                  ite_eq_right h2,
                  ite_eq_right h3,
                  ite_eq_right h4,
                  ite_eq_right h5,
                  ite_eq_right h6,
                  ite_eq_left h7,
                  getD_append_right helperRows01 (helperRows02 ++ (helperRows03 ++ (helperRows04 ++ (helperRows05 ++ (helperRows06 ++ (helperRows07 ++ (helperRows08 ++ (helperRows09 ++ (helperRows10))))))))) _ _ (by rw [helperRows01_length]; omega),
                  helperRows01_length,
                  getD_append_right helperRows02 (helperRows03 ++ (helperRows04 ++ (helperRows05 ++ (helperRows06 ++ (helperRows07 ++ (helperRows08 ++ (helperRows09 ++ (helperRows10)))))))) _ _ (by rw [helperRows02_length]; omega),
                  helperRows02_length,
                  getD_append_right helperRows03 (helperRows04 ++ (helperRows05 ++ (helperRows06 ++ (helperRows07 ++ (helperRows08 ++ (helperRows09 ++ (helperRows10))))))) _ _ (by rw [helperRows03_length]; omega),
                  helperRows03_length,
                  getD_append_right helperRows04 (helperRows05 ++ (helperRows06 ++ (helperRows07 ++ (helperRows08 ++ (helperRows09 ++ (helperRows10)))))) _ _ (by rw [helperRows04_length]; omega),
                  helperRows04_length,
                  getD_append_right helperRows05 (helperRows06 ++ (helperRows07 ++ (helperRows08 ++ (helperRows09 ++ (helperRows10))))) _ _ (by rw [helperRows05_length]; omega),
                  helperRows05_length,
                  getD_append_right helperRows06 (helperRows07 ++ (helperRows08 ++ (helperRows09 ++ (helperRows10)))) _ _ (by rw [helperRows06_length]; omega),
                  helperRows06_length,
                  getD_append_left helperRows07 (helperRows08 ++ (helperRows09 ++ (helperRows10))) _ _ (by rw [helperRows07_length]; omega)]
                rw [show j.natAbs - 1 - 1134 = j.natAbs - 1 - 189 - 189 - 189 - 189 - 189 - 189 by omega]
              ·
                by_cases h8 : j.natAbs - 1 < 1512
                · rw [ite_eq_right h1,
                    ite_eq_right h2,
                    ite_eq_right h3,
                    ite_eq_right h4,
                    ite_eq_right h5,
                    ite_eq_right h6,
                    ite_eq_right h7,
                    ite_eq_left h8,
                    getD_append_right helperRows01 (helperRows02 ++ (helperRows03 ++ (helperRows04 ++ (helperRows05 ++ (helperRows06 ++ (helperRows07 ++ (helperRows08 ++ (helperRows09 ++ (helperRows10))))))))) _ _ (by rw [helperRows01_length]; omega),
                    helperRows01_length,
                    getD_append_right helperRows02 (helperRows03 ++ (helperRows04 ++ (helperRows05 ++ (helperRows06 ++ (helperRows07 ++ (helperRows08 ++ (helperRows09 ++ (helperRows10)))))))) _ _ (by rw [helperRows02_length]; omega),
                    helperRows02_length,
                    getD_append_right helperRows03 (helperRows04 ++ (helperRows05 ++ (helperRows06 ++ (helperRows07 ++ (helperRows08 ++ (helperRows09 ++ (helperRows10))))))) _ _ (by rw [helperRows03_length]; omega),
                    helperRows03_length,
                    getD_append_right helperRows04 (helperRows05 ++ (helperRows06 ++ (helperRows07 ++ (helperRows08 ++ (helperRows09 ++ (helperRows10)))))) _ _ (by rw [helperRows04_length]; omega),
                    helperRows04_length,
                    getD_append_right helperRows05 (helperRows06 ++ (helperRows07 ++ (helperRows08 ++ (helperRows09 ++ (helperRows10))))) _ _ (by rw [helperRows05_length]; omega),
                    helperRows05_length,
                    getD_append_right helperRows06 (helperRows07 ++ (helperRows08 ++ (helperRows09 ++ (helperRows10)))) _ _ (by rw [helperRows06_length]; omega),
                    helperRows06_length,
                    getD_append_right helperRows07 (helperRows08 ++ (helperRows09 ++ (helperRows10))) _ _ (by rw [helperRows07_length]; omega),
                    helperRows07_length,
                    getD_append_left helperRows08 (helperRows09 ++ (helperRows10)) _ _ (by rw [helperRows08_length]; omega)]
                  rw [show j.natAbs - 1 - 1323 = j.natAbs - 1 - 189 - 189 - 189 - 189 - 189 - 189 - 189 by omega]
                ·
                  by_cases h9 : j.natAbs - 1 < 1701
                  · rw [ite_eq_right h1,
                      ite_eq_right h2,
                      ite_eq_right h3,
                      ite_eq_right h4,
                      ite_eq_right h5,
                      ite_eq_right h6,
                      ite_eq_right h7,
                      ite_eq_right h8,
                      ite_eq_left h9,
                      getD_append_right helperRows01 (helperRows02 ++ (helperRows03 ++ (helperRows04 ++ (helperRows05 ++ (helperRows06 ++ (helperRows07 ++ (helperRows08 ++ (helperRows09 ++ (helperRows10))))))))) _ _ (by rw [helperRows01_length]; omega),
                      helperRows01_length,
                      getD_append_right helperRows02 (helperRows03 ++ (helperRows04 ++ (helperRows05 ++ (helperRows06 ++ (helperRows07 ++ (helperRows08 ++ (helperRows09 ++ (helperRows10)))))))) _ _ (by rw [helperRows02_length]; omega),
                      helperRows02_length,
                      getD_append_right helperRows03 (helperRows04 ++ (helperRows05 ++ (helperRows06 ++ (helperRows07 ++ (helperRows08 ++ (helperRows09 ++ (helperRows10))))))) _ _ (by rw [helperRows03_length]; omega),
                      helperRows03_length,
                      getD_append_right helperRows04 (helperRows05 ++ (helperRows06 ++ (helperRows07 ++ (helperRows08 ++ (helperRows09 ++ (helperRows10)))))) _ _ (by rw [helperRows04_length]; omega),
                      helperRows04_length,
                      getD_append_right helperRows05 (helperRows06 ++ (helperRows07 ++ (helperRows08 ++ (helperRows09 ++ (helperRows10))))) _ _ (by rw [helperRows05_length]; omega),
                      helperRows05_length,
                      getD_append_right helperRows06 (helperRows07 ++ (helperRows08 ++ (helperRows09 ++ (helperRows10)))) _ _ (by rw [helperRows06_length]; omega),
                      helperRows06_length,
                      getD_append_right helperRows07 (helperRows08 ++ (helperRows09 ++ (helperRows10))) _ _ (by rw [helperRows07_length]; omega),
                      helperRows07_length,
                      getD_append_right helperRows08 (helperRows09 ++ (helperRows10)) _ _ (by rw [helperRows08_length]; omega),
                      helperRows08_length,
                      getD_append_left helperRows09 (helperRows10) _ _ (by rw [helperRows09_length]; omega)]
                    rw [show j.natAbs - 1 - 1512 = j.natAbs - 1 - 189 - 189 - 189 - 189 - 189 - 189 - 189 - 189 by omega]
                  ·
                    rw [ite_eq_right h1,
                        ite_eq_right h2,
                        ite_eq_right h3,
                        ite_eq_right h4,
                        ite_eq_right h5,
                        ite_eq_right h6,
                        ite_eq_right h7,
                        ite_eq_right h8,
                        ite_eq_right h9,
                        getD_append_right helperRows01 (helperRows02 ++ (helperRows03 ++ (helperRows04 ++ (helperRows05 ++ (helperRows06 ++ (helperRows07 ++ (helperRows08 ++ (helperRows09 ++ (helperRows10))))))))) _ _ (by rw [helperRows01_length]; omega),
                        helperRows01_length,
                        getD_append_right helperRows02 (helperRows03 ++ (helperRows04 ++ (helperRows05 ++ (helperRows06 ++ (helperRows07 ++ (helperRows08 ++ (helperRows09 ++ (helperRows10)))))))) _ _ (by rw [helperRows02_length]; omega),
                        helperRows02_length,
                        getD_append_right helperRows03 (helperRows04 ++ (helperRows05 ++ (helperRows06 ++ (helperRows07 ++ (helperRows08 ++ (helperRows09 ++ (helperRows10))))))) _ _ (by rw [helperRows03_length]; omega),
                        helperRows03_length,
                        getD_append_right helperRows04 (helperRows05 ++ (helperRows06 ++ (helperRows07 ++ (helperRows08 ++ (helperRows09 ++ (helperRows10)))))) _ _ (by rw [helperRows04_length]; omega),
                        helperRows04_length,
                        getD_append_right helperRows05 (helperRows06 ++ (helperRows07 ++ (helperRows08 ++ (helperRows09 ++ (helperRows10))))) _ _ (by rw [helperRows05_length]; omega),
                        helperRows05_length,
                        getD_append_right helperRows06 (helperRows07 ++ (helperRows08 ++ (helperRows09 ++ (helperRows10)))) _ _ (by rw [helperRows06_length]; omega),
                        helperRows06_length,
                        getD_append_right helperRows07 (helperRows08 ++ (helperRows09 ++ (helperRows10))) _ _ (by rw [helperRows07_length]; omega),
                        helperRows07_length,
                        getD_append_right helperRows08 (helperRows09 ++ (helperRows10)) _ _ (by rw [helperRows08_length]; omega),
                        helperRows08_length,
                        getD_append_right helperRows09 (helperRows10) _ _ (by rw [helperRows09_length]; omega),
                        helperRows09_length]
                    rw [show j.natAbs - 1 - 1701 = j.natAbs - 1 - 189 - 189 - 189 - 189 - 189 - 189 - 189 - 189 - 189 by omega]

theorem endsAtFast_eq_endsAt {j : Int}
    (hj : 1 ≤ j.natAbs ∧ j.natAbs ≤ 1885) :
    endsAtFast j = endsAt j := by
  obtain ⟨row, hrowdef⟩ : ∃ row, row =
      helperRows.getD (j.natAbs - 1) defaultRow := ⟨_, rfl⟩
  have hrowmem : row ∈ helperRows := by
    rw [hrowdef, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [helperRows_length]; omega)]
    exact List.getElem_mem _
  have hhelper : helperAt j = row.2.1 := by
    have h1 : helperAt j = helpers[j.natAbs - 1]'(by
        rw [helpers_length]; omega) := by
      unfold helperAt
      exact (List.getElem_eq_getD (0, 0)).symm
    have h2 : row = helperRows[j.natAbs - 1]'(by
        rw [helperRows_length]; omega) := by
      rw [hrowdef]
      exact (List.getElem_eq_getD defaultRow).symm
    rw [h1, h2]
    unfold helpers
    rw [List.getElem_map]
  have hcert := row_cert_of_mem hrowmem
  unfold endsAtFast endsAt
  rw [rowAtFast_eq_getD hj, ← hrowdef, hcert.2.2.1, hhelper]

theorem table_endsAt_of_fast
    {table : Array (Nat × (Form × Form))}
    (hfast : (table.all fun row =>
      decide (endsAtFast (row.1 : Int) = row.2)) = true)
    (hvalid : (table.all fun row =>
      decide (1 ≤ row.1 ∧ row.1 ≤ 1885)) = true) :
    (table.all fun row =>
      decide (endsAt (row.1 : Int) = row.2)) = true := by
  rw [Array.all_eq_true] at hfast hvalid ⊢
  intro i hi
  have hf := hfast i hi
  have hv := hvalid i hi
  simp only [decide_eq_true_eq] at hf hv ⊢
  rw [← endsAtFast_eq_endsAt (j := (table[i].1 : Int))
    (by simp only [Int.natAbs_natCast]; exact hv)]
  exact hf

#print axioms endsAtFast_eq_endsAt
#print axioms table_endsAt_of_fast

#print axioms rows_cert
#print axioms helperAt_endsOdd
#print axioms helperOK_of_mem

end R329Forest
