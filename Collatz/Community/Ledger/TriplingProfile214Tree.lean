import Collatz.Community.Ledger.TriplingProfile214CheckA
import Collatz.Community.Ledger.TriplingProfile214CheckB
import Collatz.Community.Ledger.TriplingProfile214CheckC
import Collatz.Community.Ledger.TriplingProfile214CheckD
import Collatz.Community.Ledger.TriplingProfile214CheckE
import Collatz.Community.Ledger.TriplingProfile214CheckF
import Collatz.Community.Ledger.TriplingProfile214CheckG
import Collatz.Community.Ledger.TriplingProfile214CheckH

/-! The whole (2;1,4) certificate is accepted. -/

namespace CollatzConjecture.TriplingProfile214

theorem accepted : check root look root 0 1 = true := (two (a := 0) (s := 1) (two (a := 0) (s := 2) (two (a := 0) (s := 4) (two (a := 0) (s := 8) (three (a := 0) (s := 16) (two (a := 0) (s := 48) ok0 ok1) (three (a := 16) (s := 48) ok2 ok3 ok4) (two (a := 32) (s := 48) ok5 ok6)) (three (a := 8) (s := 16) (two (a := 8) (s := 48) ok7 ok8) (two (a := 24) (s := 48) ok9 ok10) (three (a := 40) (s := 48) ok11 ok12 ok13))) (two (a := 4) (s := 8) (three (a := 4) (s := 16) (three (a := 4) (s := 48) ok14 ok15 ok16) (two (a := 20) (s := 48) ok17 ok18) (two (a := 36) (s := 48) ok19 ok20)) (three (a := 12) (s := 16) (two (a := 12) (s := 48) ok21 ok22) (three (a := 28) (s := 48) ok23 ok24 ok25) (two (a := 44) (s := 48) ok26 ok27)))) (two (a := 2) (s := 4) (two (a := 2) (s := 8) (two (a := 2) (s := 16) (three (a := 2) (s := 32) ok28 ok29 ok30) (three (a := 18) (s := 32) ok31 ok32 ok33)) (two (a := 10) (s := 16) (three (a := 10) (s := 32) ok34 ok35 ok36) (three (a := 26) (s := 32) ok37 ok38 ok39))) (two (a := 6) (s := 8) (two (a := 6) (s := 16) (three (a := 6) (s := 32) ok40 ok41 ok42) (three (a := 22) (s := 32) ok43 ok44 ok45)) (two (a := 14) (s := 16) (three (a := 14) (s := 32) ok46 ok47 ok48) (three (a := 30) (s := 32) ok49 ok50 ok51))))) (two (a := 1) (s := 2) (two (a := 1) (s := 4) (two (a := 1) (s := 8) (three (a := 1) (s := 16) (three (a := 1) (s := 48) ok52 ok53 ok54) (two (a := 17) (s := 48) ok55 ok56) (two (a := 33) (s := 48) ok57 ok58)) (two (a := 9) (s := 16) (three (a := 9) (s := 32) ok59 ok60 ok61) (three (a := 25) (s := 32) ok62 ok63 ok64))) (two (a := 5) (s := 8) (three (a := 5) (s := 16) (two (a := 5) (s := 48) ok65 ok66) (two (a := 21) (s := 48) ok67 ok68) (three (a := 37) (s := 48) ok69 ok70 ok71)) (three (a := 13) (s := 16) (three (a := 13) (s := 48) ok72 ok73 ok74) (two (a := 29) (s := 48) ok75 ok76) (two (a := 45) (s := 48) ok77 ok78)))) (two (a := 3) (s := 4) (two (a := 3) (s := 8) (two (a := 3) (s := 16) (three (a := 3) (s := 32) ok79 ok80 ok81) (three (a := 19) (s := 32) ok82 ok83 ok84)) (two (a := 11) (s := 16) (three (a := 11) (s := 32) ok85 ok86 ok87) (three (a := 27) (s := 32) ok88 ok89 ok90))) (two (a := 7) (s := 8) (three (a := 7) (s := 16) (three (a := 7) (s := 48) ok91 ok92 ok93) (two (a := 23) (s := 48) ok94 ok95) (two (a := 39) (s := 48) ok96 ok97)) (three (a := 15) (s := 16) (two (a := 15) (s := 48) ok98 ok99) (three (a := 31) (s := 48) ok100 ok101 ok102) (two (a := 47) (s := 48) ok103 ok104))))))

#print axioms accepted

end CollatzConjecture.TriplingProfile214
