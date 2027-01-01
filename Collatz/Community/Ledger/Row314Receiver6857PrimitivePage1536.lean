import Collatz.Community.Ledger.Row314Receiver6857PrimitiveTest

namespace CollatzConjecture.Row314Receiver6857PrimitivePage1536
open Row314Receiver6857PrimitiveTest
set_option maxRecDepth 160000
set_option maxHeartbeats 200000000

private theorem slice1536 : Good 1536 16 := page (by decide +kernel)
private theorem slice1552 : Good 1552 16 := page (by decide +kernel)
private theorem slice1568 : Good 1568 16 := page (by decide +kernel)
private theorem slice1584 : Good 1584 16 := page (by decide +kernel)
private theorem slice1600 : Good 1600 16 := page (by decide +kernel)
private theorem slice1616 : Good 1616 16 := page (by decide +kernel)
private theorem slice1632 : Good 1632 16 := page (by decide +kernel)
private theorem slice1648 : Good 1648 16 := page (by decide +kernel)
private theorem slice1664 : Good 1664 16 := page (by decide +kernel)
private theorem slice1680 : Good 1680 16 := page (by decide +kernel)
private theorem slice1696 : Good 1696 16 := page (by decide +kernel)
private theorem slice1712 : Good 1712 16 := page (by decide +kernel)
private theorem slice1728 : Good 1728 16 := page (by decide +kernel)
private theorem slice1744 : Good 1744 16 := page (by decide +kernel)
private theorem slice1760 : Good 1760 16 := page (by decide +kernel)
private theorem slice1776 : Good 1776 16 := page (by decide +kernel)
private theorem slice1792 : Good 1792 16 := page (by decide +kernel)
private theorem slice1808 : Good 1808 16 := page (by decide +kernel)
private theorem slice1824 : Good 1824 16 := page (by decide +kernel)
private theorem slice1840 : Good 1840 16 := page (by decide +kernel)
private theorem slice1856 : Good 1856 16 := page (by decide +kernel)
private theorem slice1872 : Good 1872 16 := page (by decide +kernel)
private theorem slice1888 : Good 1888 16 := page (by decide +kernel)
private theorem slice1904 : Good 1904 16 := page (by decide +kernel)
private theorem slice1920 : Good 1920 16 := page (by decide +kernel)
private theorem slice1936 : Good 1936 16 := page (by decide +kernel)
private theorem slice1952 : Good 1952 16 := page (by decide +kernel)
private theorem slice1968 : Good 1968 16 := page (by decide +kernel)
private theorem slice1984 : Good 1984 16 := page (by decide +kernel)
private theorem slice2000 : Good 2000 16 := page (by decide +kernel)
private theorem slice2016 : Good 2016 16 := page (by decide +kernel)
private theorem slice2032 : Good 2032 16 := page (by decide +kernel)

theorem complete : Good 1536 512 := (join (join (join (join (join slice1536 slice1552) (join slice1568 slice1584)) (join (join slice1600 slice1616) (join slice1632 slice1648))) (join (join (join slice1664 slice1680) (join slice1696 slice1712)) (join (join slice1728 slice1744) (join slice1760 slice1776)))) (join (join (join (join slice1792 slice1808) (join slice1824 slice1840)) (join (join slice1856 slice1872) (join slice1888 slice1904))) (join (join (join slice1920 slice1936) (join slice1952 slice1968)) (join (join slice1984 slice2000) (join slice2016 slice2032)))))
#print axioms complete
end CollatzConjecture.Row314Receiver6857PrimitivePage1536
