import Collatz.Community.Ledger.Row314Shared54Grants05B00
import Collatz.Community.Ledger.Row314Shared54Grants05B01
import Collatz.Community.Ledger.Row314Shared54Grants05B02
import Collatz.Community.Ledger.Row314Shared54Grants05B03
import Collatz.Community.Ledger.Row314Shared54Grants05B04
import Collatz.Community.Ledger.Row314Shared54Grants05B05
import Collatz.Community.Ledger.Row314Shared54Grants05B06
import Collatz.Community.Ledger.Row314Shared54Grants05B07
import Collatz.Community.Ledger.Row314Shared54Grants05B08
import Collatz.Community.Ledger.Row314Shared54Grants05B09
import Collatz.Community.Ledger.Row314Shared54Grants05B10
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Shared54Coupons
open Row314DirectAffineCoupons
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem part_15314_19683 : Span 15314 19683 := trits (r:=15314) (m:=19683) grant1663 grant1664 grant1662

theorem part_2192_6561 : Span 2192 6561 := trits (r:=2192) (m:=6561) grant1665 grant1666 part_15314_19683

theorem part_5_2187 : Span 5 2187 := trits (r:=5) (m:=2187) grant1661 part_2192_6561 grant1660

theorem part_734_2187 : Span 734 2187 := trits (r:=734) (m:=2187) grant5708 grant1658 grant1659

theorem part_5_729 : Span 5 729 := trits (r:=5) (m:=729) part_5_2187 part_734_2187 grant5523

theorem part_248_2187 : Span 248 2187 := trits (r:=248) (m:=2187) grant1621 grant1622 grant1623

theorem part_977_19683 : Span 977 19683 := trits (r:=977) (m:=19683) grant1630 grant1628 grant1629

theorem part_977_6561 : Span 977 6561 := trits (r:=977) (m:=6561) part_977_19683 grant5849 grant1627

theorem part_5351_6561 : Span 5351 6561 := trits (r:=5351) (m:=6561) grant1625 grant1626 grant1624

theorem part_977_2187 : Span 977 2187 := trits (r:=977) (m:=2187) part_977_6561 grant1631 part_5351_6561

theorem part_10454_19683 : Span 10454 19683 := trits (r:=10454) (m:=19683) grant1614 grant1615 grant1613

theorem part_3893_6561 : Span 3893 6561 := trits (r:=3893) (m:=6561) grant1612 part_10454_19683 grant1611

theorem part_19202_19683 : Span 19202 19683 := trits (r:=19202) (m:=19683) grant1618 grant1619 grant1617

theorem part_6080_6561 : Span 6080 6561 := trits (r:=6080) (m:=6561) grant1620 grant1616 part_19202_19683

theorem part_1706_2187 : Span 1706 2187 := trits (r:=1706) (m:=2187) grant1610 part_3893_6561 part_6080_6561

theorem part_248_729 : Span 248 729 := trits (r:=248) (m:=729) part_248_2187 part_977_2187 part_1706_2187

theorem part_491_6561 : Span 491 6561 := trits (r:=491) (m:=6561) grant1656 grant1654 grant1655

theorem part_4865_6561 : Span 4865 6561 := trits (r:=4865) (m:=6561) grant1653 grant1651 grant1652

theorem part_491_2187 : Span 491 2187 := trits (r:=491) (m:=2187) part_491_6561 grant1657 part_4865_6561

theorem part_9968_19683 : Span 9968 19683 := trits (r:=9968) (m:=19683) grant1634 grant1632 grant1633

theorem part_16529_19683 : Span 16529 19683 := trits (r:=16529) (m:=19683) grant1635 grant1636 grant1637

theorem part_3407_6561 : Span 3407 6561 := trits (r:=3407) (m:=6561) grant1638 part_9968_19683 part_16529_19683

theorem part_1220_2187 : Span 1220 2187 := trits (r:=1220) (m:=2187) grant5724 part_3407_6561 grant1639

theorem part_1949_6561 : Span 1949 6561 := trits (r:=1949) (m:=6561) grant1649 grant1647 grant1648

theorem part_12884_19683 : Span 12884 19683 := trits (r:=12884) (m:=19683) grant1640 grant1641 grant1642

theorem part_19445_19683 : Span 19445 19683 := trits (r:=19445) (m:=19683) grant1644 grant1645 grant1643

theorem part_6323_6561 : Span 6323 6561 := trits (r:=6323) (m:=6561) grant1646 part_12884_19683 part_19445_19683

theorem part_1949_2187 : Span 1949 2187 := trits (r:=1949) (m:=2187) part_1949_6561 grant1650 part_6323_6561

theorem part_491_729 : Span 491 729 := trits (r:=491) (m:=729) part_491_2187 part_1220_2187 part_1949_2187

theorem part_5_243 : Span 5 243 := trits (r:=5) (m:=243) part_5_729 part_248_729 part_491_729

theorem part_2273_6561 : Span 2273 6561 := trits (r:=2273) (m:=6561) grant1675 grant1676 grant1674

theorem part_17582_19683 : Span 17582 19683 := trits (r:=17582) (m:=19683) grant1671 grant1672 grant1670

theorem part_4460_6561 : Span 4460 6561 := trits (r:=4460) (m:=6561) grant1668 grant1669 part_17582_19683

theorem part_86_2187 : Span 86 2187 := trits (r:=86) (m:=2187) grant1673 part_2273_6561 part_4460_6561

theorem part_815_2187 : Span 815 2187 := trits (r:=815) (m:=2187) grant1679 grant1677 grant1678

theorem part_86_729 : Span 86 729 := trits (r:=86) (m:=729) part_86_2187 part_815_2187 grant1667

theorem part_15638_19683 : Span 15638 19683 := trits (r:=15638) (m:=19683) grant1696 grant1697 grant1698

theorem part_2516_6561 : Span 2516 6561 := trits (r:=2516) (m:=6561) grant1699 grant1700 part_15638_19683

theorem part_329_2187 : Span 329 2187 := trits (r:=329) (m:=2187) grant1702 part_2516_6561 grant1701

theorem part_1787_19683 : Span 1787 19683 := trits (r:=1787) (m:=19683) grant1693 grant1694 grant1695

theorem part_8348_19683 : Span 8348 19683 := trits (r:=8348) (m:=19683) grant1689 grant1687 grant1688

theorem part_14909_19683 : Span 14909 19683 := trits (r:=14909) (m:=19683) grant1690 grant1691 grant1692

theorem part_1787_6561 : Span 1787 6561 := trits (r:=1787) (m:=6561) part_1787_19683 part_8348_19683 part_14909_19683

theorem part_17096_19683 : Span 17096 19683 := trits (r:=17096) (m:=19683) grant1683 grant1681 grant1682

theorem part_3974_6561 : Span 3974 6561 := trits (r:=3974) (m:=6561) grant1684 grant1685 part_17096_19683

theorem part_1787_2187 : Span 1787 2187 := trits (r:=1787) (m:=2187) part_1787_6561 part_3974_6561 grant1686

theorem part_329_729 : Span 329 729 := trits (r:=329) (m:=729) part_329_2187 grant1680 part_1787_2187

theorem part_86_243 : Span 86 243 := trits (r:=86) (m:=243) part_86_729 part_329_729 grant1703

theorem part_167_6561 : Span 167 6561 := trits (r:=167) (m:=6561) grant1739 grant1740 grant1741

theorem part_4541_6561 : Span 4541 6561 := trits (r:=4541) (m:=6561) grant1745 grant1743 grant1744

theorem part_167_2187 : Span 167 2187 := trits (r:=167) (m:=2187) part_167_6561 grant1742 part_4541_6561

theorem part_3083_6561 : Span 3083 6561 := trits (r:=3083) (m:=6561) grant1727 grant1728 grant1729

theorem part_5270_6561 : Span 5270 6561 := trits (r:=5270) (m:=6561) grant1731 grant1732 grant1730

theorem part_896_2187 : Span 896 2187 := trits (r:=896) (m:=2187) grant1733 part_3083_6561 part_5270_6561

theorem part_3812_6561 : Span 3812 6561 := trits (r:=3812) (m:=6561) grant1736 grant1737 grant1735

theorem part_1625_2187 : Span 1625 2187 := trits (r:=1625) (m:=2187) grant1734 part_3812_6561 grant1738

theorem part_167_729 : Span 167 729 := trits (r:=167) (m:=729) part_167_2187 part_896_2187 part_1625_2187

theorem part_410_2187 : Span 410 2187 := trits (r:=410) (m:=2187) grant1747 grant1746 grant5671

theorem part_1139_2187 : Span 1139 2187 := trits (r:=1139) (m:=2187) grant1748 grant1749 grant1750

theorem part_4055_6561 : Span 4055 6561 := trits (r:=4055) (m:=6561) grant1753 grant1754 grant1755

theorem part_1868_2187 : Span 1868 2187 := trits (r:=1868) (m:=2187) grant1752 part_4055_6561 grant1751

theorem part_410_729 : Span 410 729 := trits (r:=410) (m:=729) part_410_2187 part_1139_2187 part_1868_2187

theorem part_653_2187 : Span 653 2187 := trits (r:=653) (m:=2187) grant1724 grant1725 grant1726

theorem part_14504_19683 : Span 14504 19683 := trits (r:=14504) (m:=19683) grant1712 grant1710 grant1711

theorem part_1382_6561 : Span 1382 6561 := trits (r:=1382) (m:=6561) grant1708 grant1709 part_14504_19683

theorem part_5756_6561 : Span 5756 6561 := trits (r:=5756) (m:=6561) grant1705 grant1706 grant1707

theorem part_1382_2187 : Span 1382 2187 := trits (r:=1382) (m:=2187) part_1382_6561 grant1704 part_5756_6561

theorem part_2111_19683 : Span 2111 19683 := trits (r:=2111) (m:=19683) grant1719 grant1717 grant1718

theorem part_8672_19683 : Span 8672 19683 := trits (r:=8672) (m:=19683) grant1714 grant1715 grant1713

theorem part_2111_6561 : Span 2111 6561 := trits (r:=2111) (m:=6561) part_2111_19683 part_8672_19683 grant1716

theorem part_6485_6561 : Span 6485 6561 := trits (r:=6485) (m:=6561) grant1722 grant1723 grant1721

theorem part_2111_2187 : Span 2111 2187 := trits (r:=2111) (m:=2187) part_2111_6561 grant1720 part_6485_6561

theorem part_653_729 : Span 653 729 := trits (r:=653) (m:=729) part_653_2187 part_1382_2187 part_2111_2187

theorem part_167_243 : Span 167 243 := trits (r:=167) (m:=243) part_167_729 part_410_729 part_653_729

theorem part_5_81 : Span 5 81 := trits (r:=5) (m:=81) part_5_243 part_86_243 part_167_243

theorem part_32_19683 : Span 32 19683 := trits (r:=32) (m:=19683) grant1495 grant1496 grant1497

theorem part_13154_19683 : Span 13154 19683 := trits (r:=13154) (m:=19683) grant1492 grant1493 grant1494

theorem part_32_6561 : Span 32 6561 := trits (r:=32) (m:=6561) part_32_19683 grant1491 part_13154_19683

theorem part_2219_6561 : Span 2219 6561 := trits (r:=2219) (m:=6561) grant1498 grant1499 grant1500

theorem part_32_2187 : Span 32 2187 := trits (r:=32) (m:=2187) part_32_6561 part_2219_6561 grant1490

theorem part_1490_6561 : Span 1490 6561 := trits (r:=1490) (m:=6561) grant5801 grant1487 grant1488

theorem part_5864_6561 : Span 5864 6561 := trits (r:=5864) (m:=6561) grant1486 grant1484 grant1485

theorem part_1490_2187 : Span 1490 2187 := trits (r:=1490) (m:=2187) part_1490_6561 grant1489 part_5864_6561

theorem part_32_729 : Span 32 729 := trits (r:=32) (m:=729) part_32_2187 grant1483 part_1490_2187

theorem part_275_2187 : Span 275 2187 := trits (r:=275) (m:=2187) grant1501 grant1502 grant1503

theorem part_275_729 : Span 275 729 := trits (r:=275) (m:=729) part_275_2187 grant5483 grant5517

theorem part_518_19683 : Span 518 19683 := trits (r:=518) (m:=19683) grant5315 grant5316 grant5317

theorem part_7079_19683 : Span 7079 19683 := trits (r:=7079) (m:=19683) grant5319 grant5320 grant5318

theorem part_518_6561 : Span 518 6561 := trits (r:=518) (m:=6561) part_518_19683 part_7079_19683 grant5314

theorem part_9266_59049 : Span 9266 59049 := trits (r:=9266) (m:=59049) grant5950 grant5951 grant5952

theorem part_9266_19683 : Span 9266 19683 := trits (r:=9266) (m:=19683) part_9266_59049 grant5321 grant5322

theorem part_15827_19683 : Span 15827 19683 := trits (r:=15827) (m:=19683) grant5324 grant5325 grant5323

theorem part_2705_6561 : Span 2705 6561 := trits (r:=2705) (m:=6561) grant5326 part_9266_19683 part_15827_19683

theorem part_518_2187 : Span 518 2187 := trits (r:=518) (m:=2187) part_518_6561 part_2705_6561 grant5281

theorem part_1247_6561 : Span 1247 6561 := trits (r:=1247) (m:=6561) grant1515 grant1513 grant1514

theorem part_1247_2187 : Span 1247 2187 := trits (r:=1247) (m:=2187) part_1247_6561 grant1511 grant1512

theorem part_4163_6561 : Span 4163 6561 := trits (r:=4163) (m:=6561) grant1510 grant1508 grant1509

theorem part_6350_6561 : Span 6350 6561 := trits (r:=6350) (m:=6561) grant1505 grant1506 grant1504

theorem part_1976_2187 : Span 1976 2187 := trits (r:=1976) (m:=2187) grant1507 part_4163_6561 part_6350_6561

theorem part_518_729 : Span 518 729 := trits (r:=518) (m:=729) part_518_2187 part_1247_2187 part_1976_2187

theorem part_32_243 : Span 32 243 := trits (r:=32) (m:=243) part_32_729 part_275_729 part_518_729

theorem part_356_19683 : Span 356 19683 := trits (r:=356) (m:=19683) grant1410 grant1408 grant1409

theorem part_356_6561 : Span 356 6561 := trits (r:=356) (m:=6561) part_356_19683 grant1411 grant1407

theorem part_2543_6561 : Span 2543 6561 := trits (r:=2543) (m:=6561) grant1403 grant1404 grant1405

theorem part_356_2187 : Span 356 2187 := trits (r:=356) (m:=2187) part_356_6561 part_2543_6561 grant1406

theorem part_1085_6561 : Span 1085 6561 := trits (r:=1085) (m:=6561) grant1390 grant1391 grant1392

theorem part_16394_19683 : Span 16394 19683 := trits (r:=16394) (m:=19683) grant1393 grant1394 grant1395

theorem part_3272_6561 : Span 3272 6561 := trits (r:=3272) (m:=6561) grant1396 grant1397 part_16394_19683

theorem part_5459_6561 : Span 5459 6561 := trits (r:=5459) (m:=6561) grant1387 grant1388 grant1389

theorem part_1085_2187 : Span 1085 2187 := trits (r:=1085) (m:=2187) part_1085_6561 part_3272_6561 part_5459_6561

theorem part_1814_6561 : Span 1814 6561 := trits (r:=1814) (m:=6561) grant1401 grant1402 grant1400

theorem part_4001_6561 : Span 4001 6561 := trits (r:=4001) (m:=6561) grant5898 grant1398 grant5817

theorem part_1814_2187 : Span 1814 2187 := trits (r:=1814) (m:=2187) part_1814_6561 part_4001_6561 grant1399

theorem part_356_729 : Span 356 729 := trits (r:=356) (m:=729) part_356_2187 part_1085_2187 part_1814_2187

theorem part_2786_6561 : Span 2786 6561 := trits (r:=2786) (m:=6561) grant1419 grant1417 grant1418

theorem part_18095_59049 : Span 18095 59049 := trits (r:=18095) (m:=59049) grant6002 grant5954 grant5953

theorem part_18095_19683 : Span 18095 19683 := trits (r:=18095) (m:=19683) part_18095_59049 grant1412 grant1413

theorem part_4973_6561 : Span 4973 6561 := trits (r:=4973) (m:=6561) grant1414 grant1415 part_18095_19683

theorem part_599_2187 : Span 599 2187 := trits (r:=599) (m:=2187) grant1416 part_2786_6561 part_4973_6561

theorem part_7889_19683 : Span 7889 19683 := trits (r:=7889) (m:=19683) grant1423 grant1424 grant1425

theorem part_14450_19683 : Span 14450 19683 := trits (r:=14450) (m:=19683) grant1427 grant1428 grant1426

theorem part_1328_6561 : Span 1328 6561 := trits (r:=1328) (m:=6561) grant1429 part_7889_19683 part_14450_19683

theorem part_5702_6561 : Span 5702 6561 := trits (r:=5702) (m:=6561) grant1422 grant1420 grant1421

theorem part_1328_2187 : Span 1328 2187 := trits (r:=1328) (m:=2187) part_1328_6561 grant5612 part_5702_6561

theorem part_4244_6561 : Span 4244 6561 := trits (r:=4244) (m:=6561) grant1433 grant1431 grant1432

theorem part_2057_2187 : Span 2057 2187 := trits (r:=2057) (m:=2187) grant1430 part_4244_6561 grant1434

theorem part_599_729 : Span 599 729 := trits (r:=599) (m:=729) part_599_2187 part_1328_2187 part_2057_2187

theorem part_113_243 : Span 113 243 := trits (r:=113) (m:=243) grant1435 part_356_729 part_599_729

theorem part_194_19683 : Span 194 19683 := trits (r:=194) (m:=19683) grant1450 grant1451 grant1449

theorem part_194_6561 : Span 194 6561 := trits (r:=194) (m:=6561) part_194_19683 grant1447 grant1448

theorem part_4568_19683 : Span 4568 19683 := trits (r:=4568) (m:=19683) grant1455 grant1456 grant1454

theorem part_4568_6561 : Span 4568 6561 := trits (r:=4568) (m:=6561) part_4568_19683 grant1457 grant1453

theorem part_194_2187 : Span 194 2187 := trits (r:=194) (m:=2187) part_194_6561 grant1452 part_4568_6561

theorem part_8213_19683 : Span 8213 19683 := trits (r:=8213) (m:=19683) grant1439 grant1437 grant1438

theorem part_14774_19683 : Span 14774 19683 := trits (r:=14774) (m:=19683) grant1440 grant1441 grant1442

theorem part_1652_6561 : Span 1652 6561 := trits (r:=1652) (m:=6561) grant1443 part_8213_19683 part_14774_19683

theorem part_6026_6561 : Span 6026 6561 := trits (r:=6026) (m:=6561) grant1445 grant1446 grant1444

theorem part_1652_2187 : Span 1652 2187 := trits (r:=1652) (m:=2187) part_1652_6561 grant5609 part_6026_6561

theorem part_194_729 : Span 194 729 := trits (r:=194) (m:=729) part_194_2187 grant1436 part_1652_2187

theorem part_11372_19683 : Span 11372 19683 := trits (r:=11372) (m:=19683) grant5433 grant5434 grant5437

theorem part_17933_19683 : Span 17933 19683 := trits (r:=17933) (m:=19683) grant5431 grant5426 grant5432

theorem part_4811_6561 : Span 4811 6561 := trits (r:=4811) (m:=6561) grant5411 part_11372_19683 part_17933_19683

theorem part_437_2187 : Span 437 2187 := trits (r:=437) (m:=2187) grant1458 grant5694 part_4811_6561

theorem part_3353_19683 : Span 3353 19683 := trits (r:=3353) (m:=19683) grant1465 grant1463 grant1464

theorem part_16475_19683 : Span 16475 19683 := trits (r:=16475) (m:=19683) grant1462 grant1460 grant1461

theorem part_3353_6561 : Span 3353 6561 := trits (r:=3353) (m:=6561) part_3353_19683 grant1466 part_16475_19683

theorem part_1166_2187 : Span 1166 2187 := trits (r:=1166) (m:=2187) grant1459 part_3353_6561 grant5657

theorem part_437_729 : Span 437 729 := trits (r:=437) (m:=729) part_437_2187 part_1166_2187 grant1467

theorem part_680_2187 : Span 680 2187 := trits (r:=680) (m:=2187) grant1471 grant1472 grant1473

theorem part_1409_19683 : Span 1409 19683 := trits (r:=1409) (m:=19683) grant1479 grant1480 grant1481

theorem part_1409_6561 : Span 1409 6561 := trits (r:=1409) (m:=6561) part_1409_19683 grant1477 grant1478

theorem part_5783_6561 : Span 5783 6561 := trits (r:=5783) (m:=6561) grant1476 grant1474 grant1475

theorem part_1409_2187 : Span 1409 2187 := trits (r:=1409) (m:=2187) part_1409_6561 grant1482 part_5783_6561

theorem part_2138_2187 : Span 2138 2187 := trits (r:=2138) (m:=2187) grant1468 grant1469 grant1470

theorem part_680_729 : Span 680 729 := trits (r:=680) (m:=729) part_680_2187 part_1409_2187 part_2138_2187

theorem part_194_243 : Span 194 243 := trits (r:=194) (m:=243) part_194_729 part_437_729 part_680_729

theorem part_32_81 : Span 32 81 := trits (r:=32) (m:=81) part_32_243 part_113_243 part_194_243

theorem part_59_729 : Span 59 729 := trits (r:=59) (m:=729) grant1528 grant1529 grant1527

theorem part_302_729 : Span 302 729 := trits (r:=302) (m:=729) grant1516 grant1517 grant5495

theorem part_10751_19683 : Span 10751 19683 := trits (r:=10751) (m:=19683) grant1524 grant1522 grant1523

theorem part_4190_6561 : Span 4190 6561 := trits (r:=4190) (m:=6561) grant1521 part_10751_19683 grant1520

theorem part_2003_2187 : Span 2003 2187 := trits (r:=2003) (m:=2187) grant1519 part_4190_6561 grant1518

theorem part_545_729 : Span 545 729 := trits (r:=545) (m:=729) grant1525 grant1526 part_2003_2187

theorem part_59_243 : Span 59 243 := trits (r:=59) (m:=243) part_59_729 part_302_729 part_545_729

theorem part_13262_19683 : Span 13262 19683 := trits (r:=13262) (m:=19683) grant1531 grant1532 grant1533

theorem part_140_6561 : Span 140 6561 := trits (r:=140) (m:=6561) grant1534 grant5783 part_13262_19683

theorem part_8888_19683 : Span 8888 19683 := trits (r:=8888) (m:=19683) grant1535 grant1536 grant1537

theorem part_15449_19683 : Span 15449 19683 := trits (r:=15449) (m:=19683) grant1539 grant1540 grant1538

theorem part_2327_6561 : Span 2327 6561 := trits (r:=2327) (m:=6561) grant1541 part_8888_19683 part_15449_19683

theorem part_140_2187 : Span 140 2187 := trits (r:=140) (m:=2187) part_140_6561 part_2327_6561 grant1530

theorem part_869_2187 : Span 869 2187 := trits (r:=869) (m:=2187) grant1544 grant1542 grant1543

theorem part_1598_2187 : Span 1598 2187 := trits (r:=1598) (m:=2187) grant1545 grant1546 grant1547

theorem part_140_729 : Span 140 729 := trits (r:=140) (m:=729) part_140_2187 part_869_2187 part_1598_2187

theorem part_383_2187 : Span 383 2187 := trits (r:=383) (m:=2187) grant5559 grant5282 grant5405

theorem part_1112_2187 : Span 1112 2187 := trits (r:=1112) (m:=2187) grant1548 grant1549 grant5711

theorem part_383_729 : Span 383 729 := trits (r:=383) (m:=729) part_383_2187 part_1112_2187 grant5513

theorem part_3542_6561 : Span 3542 6561 := trits (r:=3542) (m:=6561) grant1550 grant1551 grant1552

theorem part_5729_19683 : Span 5729 19683 := trits (r:=5729) (m:=19683) grant1556 grant1554 grant1555

theorem part_12290_19683 : Span 12290 19683 := trits (r:=12290) (m:=19683) grant1557 grant1558 grant1559

theorem part_5729_6561 : Span 5729 6561 := trits (r:=5729) (m:=6561) part_5729_19683 part_12290_19683 grant1553

theorem part_1355_2187 : Span 1355 2187 := trits (r:=1355) (m:=2187) grant1560 part_3542_6561 part_5729_6561

theorem part_626_729 : Span 626 729 := trits (r:=626) (m:=729) grant1562 part_1355_2187 grant1561

theorem part_140_243 : Span 140 243 := trits (r:=140) (m:=243) part_140_729 part_383_729 part_626_729

theorem part_221_19683 : Span 221 19683 := trits (r:=221) (m:=19683) grant1587 grant1585 grant1586

theorem part_13343_19683 : Span 13343 19683 := trits (r:=13343) (m:=19683) grant1584 grant1582 grant1583

theorem part_221_6561 : Span 221 6561 := trits (r:=221) (m:=6561) part_221_19683 grant1588 part_13343_19683

theorem part_2408_19683 : Span 2408 19683 := trits (r:=2408) (m:=19683) grant1593 grant1594 grant1595

theorem part_15530_19683 : Span 15530 19683 := trits (r:=15530) (m:=19683) grant1590 grant1591 grant1592

theorem part_2408_6561 : Span 2408 6561 := trits (r:=2408) (m:=6561) part_2408_19683 grant1589 part_15530_19683

theorem part_221_2187 : Span 221 2187 := trits (r:=221) (m:=2187) part_221_6561 part_2408_6561 grant1596

theorem part_3137_6561 : Span 3137 6561 := trits (r:=3137) (m:=6561) grant1599 grant1600 grant5808

theorem part_950_2187 : Span 950 2187 := trits (r:=950) (m:=2187) grant1598 part_3137_6561 grant1597

theorem part_221_729 : Span 221 729 := trits (r:=221) (m:=729) part_221_2187 part_950_2187 grant1581

theorem part_4838_6561 : Span 4838 6561 := trits (r:=4838) (m:=6561) grant1605 grant1606 grant1607

theorem part_464_2187 : Span 464 2187 := trits (r:=464) (m:=2187) grant1608 grant1609 part_4838_6561

theorem part_1193_2187 : Span 1193 2187 := trits (r:=1193) (m:=2187) grant1601 grant1602 grant1603

theorem part_464_729 : Span 464 729 := trits (r:=464) (m:=729) part_464_2187 part_1193_2187 grant1604

theorem part_707_6561 : Span 707 6561 := trits (r:=707) (m:=6561) grant1572 grant1573 grant1574

theorem part_9455_19683 : Span 9455 19683 := trits (r:=9455) (m:=19683) grant1578 grant1579 grant1577

theorem part_2894_6561 : Span 2894 6561 := trits (r:=2894) (m:=6561) grant1576 part_9455_19683 grant1575

theorem part_707_2187 : Span 707 2187 := trits (r:=707) (m:=2187) part_707_6561 part_2894_6561 grant1580

theorem part_123908_177147 : Span 123908 177147 := trits (r:=123908) (m:=177147) grant5945 grant5944 grant6008

theorem part_5810_59049 : Span 5810 59049 := trits (r:=5810) (m:=59049) grant5946 grant5943 part_123908_177147

theorem part_45176_59049 : Span 45176 59049 := trits (r:=45176) (m:=59049) grant5941 grant5942 grant5940

theorem part_5810_19683 : Span 5810 19683 := trits (r:=5810) (m:=19683) part_5810_59049 grant5424 part_45176_59049

theorem part_58298_59049 : Span 58298 59049 := trits (r:=58298) (m:=59049) grant5947 grant5948 grant5949

theorem part_18932_19683 : Span 18932 19683 := trits (r:=18932) (m:=19683) grant5925 grant5425 part_58298_59049

theorem part_5810_6561 : Span 5810 6561 := trits (r:=5810) (m:=6561) part_5810_19683 grant5419 part_18932_19683

theorem part_1436_2187 : Span 1436 2187 := trits (r:=1436) (m:=2187) grant5646 grant5407 part_5810_6561

theorem part_2165_6561 : Span 2165 6561 := trits (r:=2165) (m:=6561) grant1563 grant1564 grant1565

theorem part_4352_6561 : Span 4352 6561 := trits (r:=4352) (m:=6561) grant1567 grant1568 grant1566

theorem part_6539_19683 : Span 6539 19683 := trits (r:=6539) (m:=19683) grant1569 grant1570 grant1571

theorem part_6539_6561 : Span 6539 6561 := trits (r:=6539) (m:=6561) part_6539_19683 grant5879 grant5878

theorem part_2165_2187 : Span 2165 2187 := trits (r:=2165) (m:=2187) part_2165_6561 part_4352_6561 part_6539_6561

theorem part_707_729 : Span 707 729 := trits (r:=707) (m:=729) part_707_2187 part_1436_2187 part_2165_2187

theorem part_221_243 : Span 221 243 := trits (r:=221) (m:=243) part_221_729 part_464_729 part_707_729

theorem part_59_81 : Span 59 81 := trits (r:=59) (m:=81) part_59_243 part_140_243 part_221_243

theorem part_5_27 : Span 5 27 := trits (r:=5) (m:=27) part_5_81 part_32_81 part_59_81

end CollatzConjecture.Row314Shared54Coupons
