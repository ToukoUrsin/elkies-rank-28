/-
Copyright 2026 Touko Ursin.
The Lean code, the encoding and the proofs in this file are released under the Apache License,
Version 2.0; see the files LICENSE and NOTICE.

GENERATED DATA.  This file is part of the F₂ elimination certificate, computed by this project from the
relation rows of Elkies28/Rel/Data (column ids and row combinations).  Most of those rows encode
relations taken from the data of Klagsbrun, Sherman and Weigandt (https://github.com/zevklagsbrun/ElkiesCurve),
which states no licence; see the section "Relation data" of README.md and the file NOTICE.
-/
import Mathlib
import Elkies28.F2.Sound
import Elkies28.Rel.F2D.Store
import Elkies28.Rel.F2D.Core
import Elkies28.Rel.F2D.PA0
import Elkies28.Rel.F2D.PA1
import Elkies28.Rel.F2D.PA2
import Elkies28.Rel.F2D.PA3
import Elkies28.Rel.F2D.PA4
import Elkies28.Rel.F2D.PA5
import Elkies28.Rel.F2D.PA6
import Elkies28.Rel.F2D.PA7
import Elkies28.Rel.F2D.PA8
import Elkies28.Rel.F2D.PA9
import Elkies28.Rel.F2D.PA10
import Elkies28.Rel.F2D.PA11
import Elkies28.Rel.F2D.PA12
import Elkies28.Rel.F2D.PA13
import Elkies28.Rel.F2D.PA14
import Elkies28.Rel.F2D.PA15
import Elkies28.Rel.F2D.PA16
import Elkies28.Rel.F2D.PA17
import Elkies28.Rel.F2D.PA18
import Elkies28.Rel.F2D.PA19
import Elkies28.Rel.F2D.PA20
import Elkies28.Rel.F2D.PA21
import Elkies28.Rel.F2D.PA22
import Elkies28.Rel.F2D.PA23
import Elkies28.Rel.F2D.PA24
import Elkies28.Rel.F2D.PB0
import Elkies28.Rel.F2D.PB1
import Elkies28.Rel.F2D.PB2
import Elkies28.Rel.F2D.PB3
import Elkies28.Rel.F2D.PB4
import Elkies28.Rel.F2D.PB5
import Elkies28.Rel.F2D.PB6
import Elkies28.Rel.F2D.Need
import Elkies28.Rel.F2D.Cov0
import Elkies28.Rel.F2D.Cov1
import Elkies28.Rel.F2D.Cov2
import Elkies28.Rel.F2D.MB0
import Elkies28.Rel.F2D.MB1
import Elkies28.Rel.F2D.MB2
import Elkies28.Rel.F2D.MB3
import Elkies28.Rel.F2D.MB4
import Elkies28.Rel.F2D.MB5
import Elkies28.Rel.F2D.MB6
import Elkies28.Rel.F2D.MB7
import Elkies28.Rel.F2D.MB8
import Elkies28.Rel.F2D.MB9
import Elkies28.Rel.F2D.M
import Elkies28.Rel.F2D.LU0
import Elkies28.Rel.F2D.LU1
import Elkies28.Rel.F2D.LU2
import Elkies28.Rel.F2D.LU3
import Elkies28.Rel.F2D.LU4
import Elkies28.Rel.F2D.LU5
import Elkies28.Rel.F2D.LU6
import Elkies28.Rel.F2D.LU7
import Elkies28.Rel.F2D.LU8
import Elkies28.Rel.F2D.LU9
import Elkies28.Rel.F2D.LU10
import Elkies28.Rel.F2D.LU11
import Elkies28.Rel.F2D.LU12
import Elkies28.Rel.F2D.LU13
import Elkies28.Rel.F2D.LU14
import Elkies28.Rel.F2D.LU15
import Elkies28.Rel.F2D.LU16
import Elkies28.Rel.F2D.LU17
import Elkies28.Rel.F2D.LU18
import Elkies28.Rel.F2D.LU19
import Elkies28.Rel.F2D.LU20
import Elkies28.Rel.F2D.LU21
import Elkies28.Rel.F2D.LU22
import Elkies28.Rel.F2D.LU23
import Elkies28.Rel.F2D.LU24
import Elkies28.Rel.F2D.LU25
import Elkies28.Rel.F2D.LU26
import Elkies28.Rel.F2D.LU27
import Elkies28.Rel.F2D.LU28
import Elkies28.Rel.F2D.LU29
import Elkies28.Rel.F2D.LU30
import Elkies28.Rel.F2D.LU31
import Elkies28.Rel.F2D.LU32
import Elkies28.Rel.F2D.LU33
import Elkies28.Rel.F2D.LU34
import Elkies28.Rel.F2D.LU35
import Elkies28.Rel.F2D.LU36
import Elkies28.Rel.F2D.LU37
import Elkies28.Rel.F2D.LU38
import Elkies28.Rel.F2D.LU39
import Elkies28.Rel.F2D.LU40
import Elkies28.Rel.F2D.LU41
import Elkies28.Rel.F2D.LU42
import Elkies28.Rel.F2D.LU43
import Elkies28.Rel.F2D.LU44
import Elkies28.Rel.F2D.LU45
import Elkies28.Rel.F2D.LU46
import Elkies28.Rel.F2D.LU47
import Elkies28.Rel.F2D.LU48
import Elkies28.Rel.F2D.LU49
import Elkies28.Rel.F2D.LU50
import Elkies28.Rel.F2D.LU51
import Elkies28.Rel.F2D.LU52
import Elkies28.Rel.F2D.LU53
import Elkies28.Rel.F2D.LU54
import Elkies28.Rel.F2D.LU55
import Elkies28.Rel.F2D.LU56
import Elkies28.Rel.F2D.LU57
import Elkies28.Rel.F2D.LU58
import Elkies28.Rel.F2D.LU59
import Elkies28.Rel.F2D.LU60
import Elkies28.Rel.F2D.LU61
import Elkies28.Rel.F2D.LU62
import Elkies28.Rel.F2D.LU63
import Elkies28.Rel.F2D.LU64
import Elkies28.Rel.F2D.LU65
import Elkies28.Rel.F2D.LU66
import Elkies28.Rel.F2D.LU67
import Elkies28.Rel.F2D.LU68
import Elkies28.Rel.F2D.LU69
import Elkies28.Rel.F2D.LU70
import Elkies28.Rel.F2D.LU71
import Elkies28.Rel.F2D.LU72
import Elkies28.Rel.F2D.LU73
import Elkies28.Rel.F2D.LU74
import Elkies28.Rel.F2D.LU75
import Elkies28.Rel.F2D.LU76
import Elkies28.Rel.F2D.LU77
import Elkies28.Rel.F2D.LU78
import Elkies28.Rel.F2D.LU79
import Elkies28.Rel.F2D.LU80
import Elkies28.Rel.F2D.LU81
import Elkies28.Rel.F2D.LU82
import Elkies28.Rel.F2D.LU83
import Elkies28.Rel.F2D.LU84
import Elkies28.Rel.F2D.LU85
import Elkies28.Rel.F2D.LU86
import Elkies28.Rel.F2D.LU87
import Elkies28.Rel.F2D.LU88
import Elkies28.Rel.F2D.LU89
import Elkies28.Rel.F2D.LU90
import Elkies28.Rel.F2D.LU91
import Elkies28.Rel.F2D.LU92
import Elkies28.Rel.F2D.LU93
import Elkies28.Rel.F2D.LU94
import Elkies28.Rel.F2D.LU95
import Elkies28.Rel.F2D.LU96
import Elkies28.Rel.F2D.LU97
import Elkies28.Rel.F2D.LU98
import Elkies28.Rel.F2D.LU99
import Elkies28.Rel.F2D.LU100
import Elkies28.Rel.F2D.LU101
import Elkies28.Rel.F2D.LU102
import Elkies28.Rel.F2D.LU103
import Elkies28.Rel.F2D.LU104
import Elkies28.Rel.F2D.LU105
import Elkies28.Rel.F2D.LU106
import Elkies28.Rel.F2D.LU107
import Elkies28.Rel.F2D.LU108
import Elkies28.Rel.F2D.R0
import Elkies28.Rel.F2D.R1
import Elkies28.Rel.F2D.R2
import Elkies28.Rel.F2D.R3
import Elkies28.Rel.F2D.R4
import Elkies28.Rel.F2D.R5
import Elkies28.Rel.F2D.R6
import Elkies28.Rel.F2D.R7
import Elkies28.Rel.F2D.R8
import Elkies28.Rel.F2D.R9
set_option maxRecDepth 100000
namespace Elkies28.Rel.F2D
open Elkies28.F2

/-- every row used by the certificate (pivot rows of phase 1, of phase 2, basis rows), chunk by chunk -/
noncomputable def allRows : List (List ℕ) := PA0.rows ++ (PA1.rows ++ (PA2.rows ++ (PA3.rows ++ (PA4.rows ++ (PA5.rows ++ (PA6.rows ++ (PA7.rows ++ (PA8.rows ++ (PA9.rows ++ (PA10.rows ++ (PA11.rows ++ (PA12.rows ++ (PA13.rows ++ (PA14.rows ++ (PA15.rows ++ (PA16.rows ++ (PA17.rows ++ (PA18.rows ++ (PA19.rows ++ (PA20.rows ++ (PA21.rows ++ (PA22.rows ++ (PA23.rows ++ (PA24.rows ++ (PB0.rows ++ (PB1.rows ++ (PB2.rows ++ (PB3.rows ++ (PB4.rows ++ (PB5.rows ++ (PB6.rows ++ (R0.rows ++ (R1.rows ++ (R2.rows ++ (R3.rows ++ (R4.rows ++ (R5.rows ++ (R6.rows ++ (R7.rows ++ (R8.rows ++ (R9.rows)))))))))))))))))))))))))))))))))))))))))

theorem M_eq : M = MB0.blocks ++ (MB1.blocks ++ (MB2.blocks ++ (MB3.blocks ++ (MB4.blocks ++ (MB5.blocks ++ (MB6.blocks ++ (MB7.blocks ++ (MB8.blocks ++ (MB9.blocks))))))))) := rfl

/-- phase 1: core and phase-1 light columns -/
theorem phase1_one {V : Type*} [CommGroup V] (hV : ∀ x : V, x * x = 1) (cls : ℕ → V)
    (hrows : ∀ r, r ∈ allRows → RowValid cls r) :
    ∀ t, t < 48326 → cls (Store.get store t).1 = 1 := by
  unfold allRows at hrows
  have hpiv : ∀ q, 9265 ≤ q → q < 48326 → PivotOK cls (Store.get store) q := by
    intro q hq1 hq2
    by_cases c_PA0 : q ≤ 12241
    · have h := pivChunk_sound cls (Store.get store) 12241 2977 PA0.rows PA0.trs (fun r hr => hrows r (List.mem_append_left _ hr)) PA0.ok (12241 - q) (by omega)
      rw [show 12241 - (12241 - q) = q from by omega] at h
      exact h
    by_cases c_PA1 : q ≤ 13708
    · have h := pivChunk_sound cls (Store.get store) 13708 1467 PA1.rows PA1.trs (fun r hr => hrows r (List.mem_append_right _ (List.mem_append_left _ hr))) PA1.ok (13708 - q) (by omega)
      rw [show 13708 - (13708 - q) = q from by omega] at h
      exact h
    by_cases c_PA2 : q ≤ 15106
    · have h := pivChunk_sound cls (Store.get store) 15106 1398 PA2.rows PA2.trs (fun r hr => hrows r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hr)))) PA2.ok (15106 - q) (by omega)
      rw [show 15106 - (15106 - q) = q from by omega] at h
      exact h
    by_cases c_PA3 : q ≤ 16510
    · have h := pivChunk_sound cls (Store.get store) 16510 1404 PA3.rows PA3.trs (fun r hr => hrows r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hr))))) PA3.ok (16510 - q) (by omega)
      rw [show 16510 - (16510 - q) = q from by omega] at h
      exact h
    by_cases c_PA4 : q ≤ 17928
    · have h := pivChunk_sound cls (Store.get store) 17928 1418 PA4.rows PA4.trs (fun r hr => hrows r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hr)))))) PA4.ok (17928 - q) (by omega)
      rw [show 17928 - (17928 - q) = q from by omega] at h
      exact h
    by_cases c_PA5 : q ≤ 19376
    · have h := pivChunk_sound cls (Store.get store) 19376 1448 PA5.rows PA5.trs (fun r hr => hrows r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hr))))))) PA5.ok (19376 - q) (by omega)
      rw [show 19376 - (19376 - q) = q from by omega] at h
      exact h
    by_cases c_PA6 : q ≤ 20833
    · have h := pivChunk_sound cls (Store.get store) 20833 1457 PA6.rows PA6.trs (fun r hr => hrows r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hr)))))))) PA6.ok (20833 - q) (by omega)
      rw [show 20833 - (20833 - q) = q from by omega] at h
      exact h
    by_cases c_PA7 : q ≤ 22325
    · have h := pivChunk_sound cls (Store.get store) 22325 1492 PA7.rows PA7.trs (fun r hr => hrows r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hr))))))))) PA7.ok (22325 - q) (by omega)
      rw [show 22325 - (22325 - q) = q from by omega] at h
      exact h
    by_cases c_PA8 : q ≤ 23875
    · have h := pivChunk_sound cls (Store.get store) 23875 1550 PA8.rows PA8.trs (fun r hr => hrows r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hr)))))))))) PA8.ok (23875 - q) (by omega)
      rw [show 23875 - (23875 - q) = q from by omega] at h
      exact h
    by_cases c_PA9 : q ≤ 25401
    · have h := pivChunk_sound cls (Store.get store) 25401 1526 PA9.rows PA9.trs (fun r hr => hrows r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hr))))))))))) PA9.ok (25401 - q) (by omega)
      rw [show 25401 - (25401 - q) = q from by omega] at h
      exact h
    by_cases c_PA10 : q ≤ 26943
    · have h := pivChunk_sound cls (Store.get store) 26943 1542 PA10.rows PA10.trs (fun r hr => hrows r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hr)))))))))))) PA10.ok (26943 - q) (by omega)
      rw [show 26943 - (26943 - q) = q from by omega] at h
      exact h
    by_cases c_PA11 : q ≤ 28487
    · have h := pivChunk_sound cls (Store.get store) 28487 1544 PA11.rows PA11.trs (fun r hr => hrows r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hr))))))))))))) PA11.ok (28487 - q) (by omega)
      rw [show 28487 - (28487 - q) = q from by omega] at h
      exact h
    by_cases c_PA12 : q ≤ 30042
    · have h := pivChunk_sound cls (Store.get store) 30042 1555 PA12.rows PA12.trs (fun r hr => hrows r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hr)))))))))))))) PA12.ok (30042 - q) (by omega)
      rw [show 30042 - (30042 - q) = q from by omega] at h
      exact h
    by_cases c_PA13 : q ≤ 31623
    · have h := pivChunk_sound cls (Store.get store) 31623 1581 PA13.rows PA13.trs (fun r hr => hrows r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hr))))))))))))))) PA13.ok (31623 - q) (by omega)
      rw [show 31623 - (31623 - q) = q from by omega] at h
      exact h
    by_cases c_PA14 : q ≤ 33216
    · have h := pivChunk_sound cls (Store.get store) 33216 1593 PA14.rows PA14.trs (fun r hr => hrows r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hr)))))))))))))))) PA14.ok (33216 - q) (by omega)
      rw [show 33216 - (33216 - q) = q from by omega] at h
      exact h
    by_cases c_PA15 : q ≤ 34801
    · have h := pivChunk_sound cls (Store.get store) 34801 1585 PA15.rows PA15.trs (fun r hr => hrows r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hr))))))))))))))))) PA15.ok (34801 - q) (by omega)
      rw [show 34801 - (34801 - q) = q from by omega] at h
      exact h
    by_cases c_PA16 : q ≤ 36369
    · have h := pivChunk_sound cls (Store.get store) 36369 1568 PA16.rows PA16.trs (fun r hr => hrows r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hr)))))))))))))))))) PA16.ok (36369 - q) (by omega)
      rw [show 36369 - (36369 - q) = q from by omega] at h
      exact h
    by_cases c_PA17 : q ≤ 37924
    · have h := pivChunk_sound cls (Store.get store) 37924 1555 PA17.rows PA17.trs (fun r hr => hrows r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hr))))))))))))))))))) PA17.ok (37924 - q) (by omega)
      rw [show 37924 - (37924 - q) = q from by omega] at h
      exact h
    by_cases c_PA18 : q ≤ 39457
    · have h := pivChunk_sound cls (Store.get store) 39457 1533 PA18.rows PA18.trs (fun r hr => hrows r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hr)))))))))))))))))))) PA18.ok (39457 - q) (by omega)
      rw [show 39457 - (39457 - q) = q from by omega] at h
      exact h
    by_cases c_PA19 : q ≤ 40975
    · have h := pivChunk_sound cls (Store.get store) 40975 1518 PA19.rows PA19.trs (fun r hr => hrows r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hr))))))))))))))))))))) PA19.ok (40975 - q) (by omega)
      rw [show 40975 - (40975 - q) = q from by omega] at h
      exact h
    by_cases c_PA20 : q ≤ 42485
    · have h := pivChunk_sound cls (Store.get store) 42485 1510 PA20.rows PA20.trs (fun r hr => hrows r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hr)))))))))))))))))))))) PA20.ok (42485 - q) (by omega)
      rw [show 42485 - (42485 - q) = q from by omega] at h
      exact h
    by_cases c_PA21 : q ≤ 43966
    · have h := pivChunk_sound cls (Store.get store) 43966 1481 PA21.rows PA21.trs (fun r hr => hrows r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hr))))))))))))))))))))))) PA21.ok (43966 - q) (by omega)
      rw [show 43966 - (43966 - q) = q from by omega] at h
      exact h
    by_cases c_PA22 : q ≤ 45462
    · have h := pivChunk_sound cls (Store.get store) 45462 1496 PA22.rows PA22.trs (fun r hr => hrows r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hr)))))))))))))))))))))))) PA22.ok (45462 - q) (by omega)
      rw [show 45462 - (45462 - q) = q from by omega] at h
      exact h
    by_cases c_PA23 : q ≤ 46951
    · have h := pivChunk_sound cls (Store.get store) 46951 1489 PA23.rows PA23.trs (fun r hr => hrows r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hr))))))))))))))))))))))))) PA23.ok (46951 - q) (by omega)
      rw [show 46951 - (46951 - q) = q from by omega] at h
      exact h
    by_cases c_PA24 : q ≤ 48325
    · have h := pivChunk_sound cls (Store.get store) 48325 1374 PA24.rows PA24.trs (fun r hr => hrows r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hr)))))))))))))))))))))))))) PA24.ok (48325 - q) (by omega)
      rw [show 48325 - (48325 - q) = q from by omega] at h
      exact h
    exact absurd hq2 (by omega)
  have hM : ∀ b, b ∈ M → ∀ m, m ∈ b → RedOK cls (Store.get store) 48326 m := by
    rw [M_eq]
    exact (fa_app (P := fun b => ∀ m, m ∈ b → RedOK cls (Store.get store) 48326 m) (redChunk_sound cls (Store.get store) 48326 MB0.blocks R0.rows R0.trs (fun r hr => hrows r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hr)))))))))))))))))))))))))))))))))) R0.ok) (fa_app (P := fun b => ∀ m, m ∈ b → RedOK cls (Store.get store) 48326 m) (redChunk_sound cls (Store.get store) 48326 MB1.blocks R1.rows R1.trs (fun r hr => hrows r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hr))))))))))))))))))))))))))))))))))) R1.ok) (fa_app (P := fun b => ∀ m, m ∈ b → RedOK cls (Store.get store) 48326 m) (redChunk_sound cls (Store.get store) 48326 MB2.blocks R2.rows R2.trs (fun r hr => hrows r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hr)))))))))))))))))))))))))))))))))))) R2.ok) (fa_app (P := fun b => ∀ m, m ∈ b → RedOK cls (Store.get store) 48326 m) (redChunk_sound cls (Store.get store) 48326 MB3.blocks R3.rows R3.trs (fun r hr => hrows r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hr))))))))))))))))))))))))))))))))))))) R3.ok) (fa_app (P := fun b => ∀ m, m ∈ b → RedOK cls (Store.get store) 48326 m) (redChunk_sound cls (Store.get store) 48326 MB4.blocks R4.rows R4.trs (fun r hr => hrows r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hr)))))))))))))))))))))))))))))))))))))) R4.ok) (fa_app (P := fun b => ∀ m, m ∈ b → RedOK cls (Store.get store) 48326 m) (redChunk_sound cls (Store.get store) 48326 MB5.blocks R5.rows R5.trs (fun r hr => hrows r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hr))))))))))))))))))))))))))))))))))))))) R5.ok) (fa_app (P := fun b => ∀ m, m ∈ b → RedOK cls (Store.get store) 48326 m) (redChunk_sound cls (Store.get store) 48326 MB6.blocks R6.rows R6.trs (fun r hr => hrows r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hr)))))))))))))))))))))))))))))))))))))))) R6.ok) (fa_app (P := fun b => ∀ m, m ∈ b → RedOK cls (Store.get store) 48326 m) (redChunk_sound cls (Store.get store) 48326 MB7.blocks R7.rows R7.trs (fun r hr => hrows r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hr))))))))))))))))))))))))))))))))))))))))) R7.ok) (fa_app (P := fun b => ∀ m, m ∈ b → RedOK cls (Store.get store) 48326 m) (redChunk_sound cls (Store.get store) 48326 MB8.blocks R8.rows R8.trs (fun r hr => hrows r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hr)))))))))))))))))))))))))))))))))))))))))) R8.ok) (redChunk_sound cls (Store.get store) 48326 MB9.blocks R9.rows R9.trs (fun r hr => hrows r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hr)))))))))))))))))))))))))))))))))))))))))) R9.ok))))))))))
  have hlu : ∀ j, j < 9265 → LUOK M j := by
    intro j hj
    by_cases c_LU0 : j ≤ 42
    · have h := luChunk_sound M 42 43 LU0.xs LU0.ok (42 - j) (by omega)
      rw [show 42 - (42 - j) = j from by omega] at h
      exact h
    by_cases c_LU1 : j ≤ 85
    · have h := luChunk_sound M 85 43 LU1.xs LU1.ok (85 - j) (by omega)
      rw [show 85 - (85 - j) = j from by omega] at h
      exact h
    by_cases c_LU2 : j ≤ 128
    · have h := luChunk_sound M 128 43 LU2.xs LU2.ok (128 - j) (by omega)
      rw [show 128 - (128 - j) = j from by omega] at h
      exact h
    by_cases c_LU3 : j ≤ 171
    · have h := luChunk_sound M 171 43 LU3.xs LU3.ok (171 - j) (by omega)
      rw [show 171 - (171 - j) = j from by omega] at h
      exact h
    by_cases c_LU4 : j ≤ 215
    · have h := luChunk_sound M 215 44 LU4.xs LU4.ok (215 - j) (by omega)
      rw [show 215 - (215 - j) = j from by omega] at h
      exact h
    by_cases c_LU5 : j ≤ 259
    · have h := luChunk_sound M 259 44 LU5.xs LU5.ok (259 - j) (by omega)
      rw [show 259 - (259 - j) = j from by omega] at h
      exact h
    by_cases c_LU6 : j ≤ 303
    · have h := luChunk_sound M 303 44 LU6.xs LU6.ok (303 - j) (by omega)
      rw [show 303 - (303 - j) = j from by omega] at h
      exact h
    by_cases c_LU7 : j ≤ 347
    · have h := luChunk_sound M 347 44 LU7.xs LU7.ok (347 - j) (by omega)
      rw [show 347 - (347 - j) = j from by omega] at h
      exact h
    by_cases c_LU8 : j ≤ 391
    · have h := luChunk_sound M 391 44 LU8.xs LU8.ok (391 - j) (by omega)
      rw [show 391 - (391 - j) = j from by omega] at h
      exact h
    by_cases c_LU9 : j ≤ 436
    · have h := luChunk_sound M 436 45 LU9.xs LU9.ok (436 - j) (by omega)
      rw [show 436 - (436 - j) = j from by omega] at h
      exact h
    by_cases c_LU10 : j ≤ 481
    · have h := luChunk_sound M 481 45 LU10.xs LU10.ok (481 - j) (by omega)
      rw [show 481 - (481 - j) = j from by omega] at h
      exact h
    by_cases c_LU11 : j ≤ 526
    · have h := luChunk_sound M 526 45 LU11.xs LU11.ok (526 - j) (by omega)
      rw [show 526 - (526 - j) = j from by omega] at h
      exact h
    by_cases c_LU12 : j ≤ 571
    · have h := luChunk_sound M 571 45 LU12.xs LU12.ok (571 - j) (by omega)
      rw [show 571 - (571 - j) = j from by omega] at h
      exact h
    by_cases c_LU13 : j ≤ 617
    · have h := luChunk_sound M 617 46 LU13.xs LU13.ok (617 - j) (by omega)
      rw [show 617 - (617 - j) = j from by omega] at h
      exact h
    by_cases c_LU14 : j ≤ 663
    · have h := luChunk_sound M 663 46 LU14.xs LU14.ok (663 - j) (by omega)
      rw [show 663 - (663 - j) = j from by omega] at h
      exact h
    by_cases c_LU15 : j ≤ 709
    · have h := luChunk_sound M 709 46 LU15.xs LU15.ok (709 - j) (by omega)
      rw [show 709 - (709 - j) = j from by omega] at h
      exact h
    by_cases c_LU16 : j ≤ 755
    · have h := luChunk_sound M 755 46 LU16.xs LU16.ok (755 - j) (by omega)
      rw [show 755 - (755 - j) = j from by omega] at h
      exact h
    by_cases c_LU17 : j ≤ 802
    · have h := luChunk_sound M 802 47 LU17.xs LU17.ok (802 - j) (by omega)
      rw [show 802 - (802 - j) = j from by omega] at h
      exact h
    by_cases c_LU18 : j ≤ 849
    · have h := luChunk_sound M 849 47 LU18.xs LU18.ok (849 - j) (by omega)
      rw [show 849 - (849 - j) = j from by omega] at h
      exact h
    by_cases c_LU19 : j ≤ 896
    · have h := luChunk_sound M 896 47 LU19.xs LU19.ok (896 - j) (by omega)
      rw [show 896 - (896 - j) = j from by omega] at h
      exact h
    by_cases c_LU20 : j ≤ 943
    · have h := luChunk_sound M 943 47 LU20.xs LU20.ok (943 - j) (by omega)
      rw [show 943 - (943 - j) = j from by omega] at h
      exact h
    by_cases c_LU21 : j ≤ 991
    · have h := luChunk_sound M 991 48 LU21.xs LU21.ok (991 - j) (by omega)
      rw [show 991 - (991 - j) = j from by omega] at h
      exact h
    by_cases c_LU22 : j ≤ 1039
    · have h := luChunk_sound M 1039 48 LU22.xs LU22.ok (1039 - j) (by omega)
      rw [show 1039 - (1039 - j) = j from by omega] at h
      exact h
    by_cases c_LU23 : j ≤ 1087
    · have h := luChunk_sound M 1087 48 LU23.xs LU23.ok (1087 - j) (by omega)
      rw [show 1087 - (1087 - j) = j from by omega] at h
      exact h
    by_cases c_LU24 : j ≤ 1136
    · have h := luChunk_sound M 1136 49 LU24.xs LU24.ok (1136 - j) (by omega)
      rw [show 1136 - (1136 - j) = j from by omega] at h
      exact h
    by_cases c_LU25 : j ≤ 1185
    · have h := luChunk_sound M 1185 49 LU25.xs LU25.ok (1185 - j) (by omega)
      rw [show 1185 - (1185 - j) = j from by omega] at h
      exact h
    by_cases c_LU26 : j ≤ 1234
    · have h := luChunk_sound M 1234 49 LU26.xs LU26.ok (1234 - j) (by omega)
      rw [show 1234 - (1234 - j) = j from by omega] at h
      exact h
    by_cases c_LU27 : j ≤ 1283
    · have h := luChunk_sound M 1283 49 LU27.xs LU27.ok (1283 - j) (by omega)
      rw [show 1283 - (1283 - j) = j from by omega] at h
      exact h
    by_cases c_LU28 : j ≤ 1333
    · have h := luChunk_sound M 1333 50 LU28.xs LU28.ok (1333 - j) (by omega)
      rw [show 1333 - (1333 - j) = j from by omega] at h
      exact h
    by_cases c_LU29 : j ≤ 1383
    · have h := luChunk_sound M 1383 50 LU29.xs LU29.ok (1383 - j) (by omega)
      rw [show 1383 - (1383 - j) = j from by omega] at h
      exact h
    by_cases c_LU30 : j ≤ 1433
    · have h := luChunk_sound M 1433 50 LU30.xs LU30.ok (1433 - j) (by omega)
      rw [show 1433 - (1433 - j) = j from by omega] at h
      exact h
    by_cases c_LU31 : j ≤ 1484
    · have h := luChunk_sound M 1484 51 LU31.xs LU31.ok (1484 - j) (by omega)
      rw [show 1484 - (1484 - j) = j from by omega] at h
      exact h
    by_cases c_LU32 : j ≤ 1535
    · have h := luChunk_sound M 1535 51 LU32.xs LU32.ok (1535 - j) (by omega)
      rw [show 1535 - (1535 - j) = j from by omega] at h
      exact h
    by_cases c_LU33 : j ≤ 1586
    · have h := luChunk_sound M 1586 51 LU33.xs LU33.ok (1586 - j) (by omega)
      rw [show 1586 - (1586 - j) = j from by omega] at h
      exact h
    by_cases c_LU34 : j ≤ 1638
    · have h := luChunk_sound M 1638 52 LU34.xs LU34.ok (1638 - j) (by omega)
      rw [show 1638 - (1638 - j) = j from by omega] at h
      exact h
    by_cases c_LU35 : j ≤ 1690
    · have h := luChunk_sound M 1690 52 LU35.xs LU35.ok (1690 - j) (by omega)
      rw [show 1690 - (1690 - j) = j from by omega] at h
      exact h
    by_cases c_LU36 : j ≤ 1742
    · have h := luChunk_sound M 1742 52 LU36.xs LU36.ok (1742 - j) (by omega)
      rw [show 1742 - (1742 - j) = j from by omega] at h
      exact h
    by_cases c_LU37 : j ≤ 1795
    · have h := luChunk_sound M 1795 53 LU37.xs LU37.ok (1795 - j) (by omega)
      rw [show 1795 - (1795 - j) = j from by omega] at h
      exact h
    by_cases c_LU38 : j ≤ 1848
    · have h := luChunk_sound M 1848 53 LU38.xs LU38.ok (1848 - j) (by omega)
      rw [show 1848 - (1848 - j) = j from by omega] at h
      exact h
    by_cases c_LU39 : j ≤ 1902
    · have h := luChunk_sound M 1902 54 LU39.xs LU39.ok (1902 - j) (by omega)
      rw [show 1902 - (1902 - j) = j from by omega] at h
      exact h
    by_cases c_LU40 : j ≤ 1956
    · have h := luChunk_sound M 1956 54 LU40.xs LU40.ok (1956 - j) (by omega)
      rw [show 1956 - (1956 - j) = j from by omega] at h
      exact h
    by_cases c_LU41 : j ≤ 2010
    · have h := luChunk_sound M 2010 54 LU41.xs LU41.ok (2010 - j) (by omega)
      rw [show 2010 - (2010 - j) = j from by omega] at h
      exact h
    by_cases c_LU42 : j ≤ 2065
    · have h := luChunk_sound M 2065 55 LU42.xs LU42.ok (2065 - j) (by omega)
      rw [show 2065 - (2065 - j) = j from by omega] at h
      exact h
    by_cases c_LU43 : j ≤ 2120
    · have h := luChunk_sound M 2120 55 LU43.xs LU43.ok (2120 - j) (by omega)
      rw [show 2120 - (2120 - j) = j from by omega] at h
      exact h
    by_cases c_LU44 : j ≤ 2176
    · have h := luChunk_sound M 2176 56 LU44.xs LU44.ok (2176 - j) (by omega)
      rw [show 2176 - (2176 - j) = j from by omega] at h
      exact h
    by_cases c_LU45 : j ≤ 2232
    · have h := luChunk_sound M 2232 56 LU45.xs LU45.ok (2232 - j) (by omega)
      rw [show 2232 - (2232 - j) = j from by omega] at h
      exact h
    by_cases c_LU46 : j ≤ 2289
    · have h := luChunk_sound M 2289 57 LU46.xs LU46.ok (2289 - j) (by omega)
      rw [show 2289 - (2289 - j) = j from by omega] at h
      exact h
    by_cases c_LU47 : j ≤ 2346
    · have h := luChunk_sound M 2346 57 LU47.xs LU47.ok (2346 - j) (by omega)
      rw [show 2346 - (2346 - j) = j from by omega] at h
      exact h
    by_cases c_LU48 : j ≤ 2404
    · have h := luChunk_sound M 2404 58 LU48.xs LU48.ok (2404 - j) (by omega)
      rw [show 2404 - (2404 - j) = j from by omega] at h
      exact h
    by_cases c_LU49 : j ≤ 2462
    · have h := luChunk_sound M 2462 58 LU49.xs LU49.ok (2462 - j) (by omega)
      rw [show 2462 - (2462 - j) = j from by omega] at h
      exact h
    by_cases c_LU50 : j ≤ 2521
    · have h := luChunk_sound M 2521 59 LU50.xs LU50.ok (2521 - j) (by omega)
      rw [show 2521 - (2521 - j) = j from by omega] at h
      exact h
    by_cases c_LU51 : j ≤ 2580
    · have h := luChunk_sound M 2580 59 LU51.xs LU51.ok (2580 - j) (by omega)
      rw [show 2580 - (2580 - j) = j from by omega] at h
      exact h
    by_cases c_LU52 : j ≤ 2640
    · have h := luChunk_sound M 2640 60 LU52.xs LU52.ok (2640 - j) (by omega)
      rw [show 2640 - (2640 - j) = j from by omega] at h
      exact h
    by_cases c_LU53 : j ≤ 2700
    · have h := luChunk_sound M 2700 60 LU53.xs LU53.ok (2700 - j) (by omega)
      rw [show 2700 - (2700 - j) = j from by omega] at h
      exact h
    by_cases c_LU54 : j ≤ 2761
    · have h := luChunk_sound M 2761 61 LU54.xs LU54.ok (2761 - j) (by omega)
      rw [show 2761 - (2761 - j) = j from by omega] at h
      exact h
    by_cases c_LU55 : j ≤ 2822
    · have h := luChunk_sound M 2822 61 LU55.xs LU55.ok (2822 - j) (by omega)
      rw [show 2822 - (2822 - j) = j from by omega] at h
      exact h
    by_cases c_LU56 : j ≤ 2884
    · have h := luChunk_sound M 2884 62 LU56.xs LU56.ok (2884 - j) (by omega)
      rw [show 2884 - (2884 - j) = j from by omega] at h
      exact h
    by_cases c_LU57 : j ≤ 2947
    · have h := luChunk_sound M 2947 63 LU57.xs LU57.ok (2947 - j) (by omega)
      rw [show 2947 - (2947 - j) = j from by omega] at h
      exact h
    by_cases c_LU58 : j ≤ 3010
    · have h := luChunk_sound M 3010 63 LU58.xs LU58.ok (3010 - j) (by omega)
      rw [show 3010 - (3010 - j) = j from by omega] at h
      exact h
    by_cases c_LU59 : j ≤ 3074
    · have h := luChunk_sound M 3074 64 LU59.xs LU59.ok (3074 - j) (by omega)
      rw [show 3074 - (3074 - j) = j from by omega] at h
      exact h
    by_cases c_LU60 : j ≤ 3138
    · have h := luChunk_sound M 3138 64 LU60.xs LU60.ok (3138 - j) (by omega)
      rw [show 3138 - (3138 - j) = j from by omega] at h
      exact h
    by_cases c_LU61 : j ≤ 3203
    · have h := luChunk_sound M 3203 65 LU61.xs LU61.ok (3203 - j) (by omega)
      rw [show 3203 - (3203 - j) = j from by omega] at h
      exact h
    by_cases c_LU62 : j ≤ 3269
    · have h := luChunk_sound M 3269 66 LU62.xs LU62.ok (3269 - j) (by omega)
      rw [show 3269 - (3269 - j) = j from by omega] at h
      exact h
    by_cases c_LU63 : j ≤ 3336
    · have h := luChunk_sound M 3336 67 LU63.xs LU63.ok (3336 - j) (by omega)
      rw [show 3336 - (3336 - j) = j from by omega] at h
      exact h
    by_cases c_LU64 : j ≤ 3403
    · have h := luChunk_sound M 3403 67 LU64.xs LU64.ok (3403 - j) (by omega)
      rw [show 3403 - (3403 - j) = j from by omega] at h
      exact h
    by_cases c_LU65 : j ≤ 3471
    · have h := luChunk_sound M 3471 68 LU65.xs LU65.ok (3471 - j) (by omega)
      rw [show 3471 - (3471 - j) = j from by omega] at h
      exact h
    by_cases c_LU66 : j ≤ 3540
    · have h := luChunk_sound M 3540 69 LU66.xs LU66.ok (3540 - j) (by omega)
      rw [show 3540 - (3540 - j) = j from by omega] at h
      exact h
    by_cases c_LU67 : j ≤ 3610
    · have h := luChunk_sound M 3610 70 LU67.xs LU67.ok (3610 - j) (by omega)
      rw [show 3610 - (3610 - j) = j from by omega] at h
      exact h
    by_cases c_LU68 : j ≤ 3681
    · have h := luChunk_sound M 3681 71 LU68.xs LU68.ok (3681 - j) (by omega)
      rw [show 3681 - (3681 - j) = j from by omega] at h
      exact h
    by_cases c_LU69 : j ≤ 3753
    · have h := luChunk_sound M 3753 72 LU69.xs LU69.ok (3753 - j) (by omega)
      rw [show 3753 - (3753 - j) = j from by omega] at h
      exact h
    by_cases c_LU70 : j ≤ 3826
    · have h := luChunk_sound M 3826 73 LU70.xs LU70.ok (3826 - j) (by omega)
      rw [show 3826 - (3826 - j) = j from by omega] at h
      exact h
    by_cases c_LU71 : j ≤ 3900
    · have h := luChunk_sound M 3900 74 LU71.xs LU71.ok (3900 - j) (by omega)
      rw [show 3900 - (3900 - j) = j from by omega] at h
      exact h
    by_cases c_LU72 : j ≤ 3975
    · have h := luChunk_sound M 3975 75 LU72.xs LU72.ok (3975 - j) (by omega)
      rw [show 3975 - (3975 - j) = j from by omega] at h
      exact h
    by_cases c_LU73 : j ≤ 4051
    · have h := luChunk_sound M 4051 76 LU73.xs LU73.ok (4051 - j) (by omega)
      rw [show 4051 - (4051 - j) = j from by omega] at h
      exact h
    by_cases c_LU74 : j ≤ 4128
    · have h := luChunk_sound M 4128 77 LU74.xs LU74.ok (4128 - j) (by omega)
      rw [show 4128 - (4128 - j) = j from by omega] at h
      exact h
    by_cases c_LU75 : j ≤ 4206
    · have h := luChunk_sound M 4206 78 LU75.xs LU75.ok (4206 - j) (by omega)
      rw [show 4206 - (4206 - j) = j from by omega] at h
      exact h
    by_cases c_LU76 : j ≤ 4285
    · have h := luChunk_sound M 4285 79 LU76.xs LU76.ok (4285 - j) (by omega)
      rw [show 4285 - (4285 - j) = j from by omega] at h
      exact h
    by_cases c_LU77 : j ≤ 4365
    · have h := luChunk_sound M 4365 80 LU77.xs LU77.ok (4365 - j) (by omega)
      rw [show 4365 - (4365 - j) = j from by omega] at h
      exact h
    by_cases c_LU78 : j ≤ 4447
    · have h := luChunk_sound M 4447 82 LU78.xs LU78.ok (4447 - j) (by omega)
      rw [show 4447 - (4447 - j) = j from by omega] at h
      exact h
    by_cases c_LU79 : j ≤ 4530
    · have h := luChunk_sound M 4530 83 LU79.xs LU79.ok (4530 - j) (by omega)
      rw [show 4530 - (4530 - j) = j from by omega] at h
      exact h
    by_cases c_LU80 : j ≤ 4615
    · have h := luChunk_sound M 4615 85 LU80.xs LU80.ok (4615 - j) (by omega)
      rw [show 4615 - (4615 - j) = j from by omega] at h
      exact h
    by_cases c_LU81 : j ≤ 4701
    · have h := luChunk_sound M 4701 86 LU81.xs LU81.ok (4701 - j) (by omega)
      rw [show 4701 - (4701 - j) = j from by omega] at h
      exact h
    by_cases c_LU82 : j ≤ 4789
    · have h := luChunk_sound M 4789 88 LU82.xs LU82.ok (4789 - j) (by omega)
      rw [show 4789 - (4789 - j) = j from by omega] at h
      exact h
    by_cases c_LU83 : j ≤ 4879
    · have h := luChunk_sound M 4879 90 LU83.xs LU83.ok (4879 - j) (by omega)
      rw [show 4879 - (4879 - j) = j from by omega] at h
      exact h
    by_cases c_LU84 : j ≤ 4971
    · have h := luChunk_sound M 4971 92 LU84.xs LU84.ok (4971 - j) (by omega)
      rw [show 4971 - (4971 - j) = j from by omega] at h
      exact h
    by_cases c_LU85 : j ≤ 5065
    · have h := luChunk_sound M 5065 94 LU85.xs LU85.ok (5065 - j) (by omega)
      rw [show 5065 - (5065 - j) = j from by omega] at h
      exact h
    by_cases c_LU86 : j ≤ 5161
    · have h := luChunk_sound M 5161 96 LU86.xs LU86.ok (5161 - j) (by omega)
      rw [show 5161 - (5161 - j) = j from by omega] at h
      exact h
    by_cases c_LU87 : j ≤ 5259
    · have h := luChunk_sound M 5259 98 LU87.xs LU87.ok (5259 - j) (by omega)
      rw [show 5259 - (5259 - j) = j from by omega] at h
      exact h
    by_cases c_LU88 : j ≤ 5360
    · have h := luChunk_sound M 5360 101 LU88.xs LU88.ok (5360 - j) (by omega)
      rw [show 5360 - (5360 - j) = j from by omega] at h
      exact h
    by_cases c_LU89 : j ≤ 5463
    · have h := luChunk_sound M 5463 103 LU89.xs LU89.ok (5463 - j) (by omega)
      rw [show 5463 - (5463 - j) = j from by omega] at h
      exact h
    by_cases c_LU90 : j ≤ 5569
    · have h := luChunk_sound M 5569 106 LU90.xs LU90.ok (5569 - j) (by omega)
      rw [show 5569 - (5569 - j) = j from by omega] at h
      exact h
    by_cases c_LU91 : j ≤ 5678
    · have h := luChunk_sound M 5678 109 LU91.xs LU91.ok (5678 - j) (by omega)
      rw [show 5678 - (5678 - j) = j from by omega] at h
      exact h
    by_cases c_LU92 : j ≤ 5791
    · have h := luChunk_sound M 5791 113 LU92.xs LU92.ok (5791 - j) (by omega)
      rw [show 5791 - (5791 - j) = j from by omega] at h
      exact h
    by_cases c_LU93 : j ≤ 5908
    · have h := luChunk_sound M 5908 117 LU93.xs LU93.ok (5908 - j) (by omega)
      rw [show 5908 - (5908 - j) = j from by omega] at h
      exact h
    by_cases c_LU94 : j ≤ 6029
    · have h := luChunk_sound M 6029 121 LU94.xs LU94.ok (6029 - j) (by omega)
      rw [show 6029 - (6029 - j) = j from by omega] at h
      exact h
    by_cases c_LU95 : j ≤ 6155
    · have h := luChunk_sound M 6155 126 LU95.xs LU95.ok (6155 - j) (by omega)
      rw [show 6155 - (6155 - j) = j from by omega] at h
      exact h
    by_cases c_LU96 : j ≤ 6286
    · have h := luChunk_sound M 6286 131 LU96.xs LU96.ok (6286 - j) (by omega)
      rw [show 6286 - (6286 - j) = j from by omega] at h
      exact h
    by_cases c_LU97 : j ≤ 6423
    · have h := luChunk_sound M 6423 137 LU97.xs LU97.ok (6423 - j) (by omega)
      rw [show 6423 - (6423 - j) = j from by omega] at h
      exact h
    by_cases c_LU98 : j ≤ 6567
    · have h := luChunk_sound M 6567 144 LU98.xs LU98.ok (6567 - j) (by omega)
      rw [show 6567 - (6567 - j) = j from by omega] at h
      exact h
    by_cases c_LU99 : j ≤ 6719
    · have h := luChunk_sound M 6719 152 LU99.xs LU99.ok (6719 - j) (by omega)
      rw [show 6719 - (6719 - j) = j from by omega] at h
      exact h
    by_cases c_LU100 : j ≤ 6881
    · have h := luChunk_sound M 6881 162 LU100.xs LU100.ok (6881 - j) (by omega)
      rw [show 6881 - (6881 - j) = j from by omega] at h
      exact h
    by_cases c_LU101 : j ≤ 7055
    · have h := luChunk_sound M 7055 174 LU101.xs LU101.ok (7055 - j) (by omega)
      rw [show 7055 - (7055 - j) = j from by omega] at h
      exact h
    by_cases c_LU102 : j ≤ 7244
    · have h := luChunk_sound M 7244 189 LU102.xs LU102.ok (7244 - j) (by omega)
      rw [show 7244 - (7244 - j) = j from by omega] at h
      exact h
    by_cases c_LU103 : j ≤ 7452
    · have h := luChunk_sound M 7452 208 LU103.xs LU103.ok (7452 - j) (by omega)
      rw [show 7452 - (7452 - j) = j from by omega] at h
      exact h
    by_cases c_LU104 : j ≤ 7688
    · have h := luChunk_sound M 7688 236 LU104.xs LU104.ok (7688 - j) (by omega)
      rw [show 7688 - (7688 - j) = j from by omega] at h
      exact h
    by_cases c_LU105 : j ≤ 7966
    · have h := luChunk_sound M 7966 278 LU105.xs LU105.ok (7966 - j) (by omega)
      rw [show 7966 - (7966 - j) = j from by omega] at h
      exact h
    by_cases c_LU106 : j ≤ 8323
    · have h := luChunk_sound M 8323 357 LU106.xs LU106.ok (8323 - j) (by omega)
      rw [show 8323 - (8323 - j) = j from by omega] at h
      exact h
    by_cases c_LU107 : j ≤ 8970
    · have h := luChunk_sound M 8970 647 LU107.xs LU107.ok (8970 - j) (by omega)
      rw [show 8970 - (8970 - j) = j from by omega] at h
      exact h
    by_cases c_LU108 : j ≤ 9264
    · have h := luChunk_sound M 9264 294 LU108.xs LU108.ok (9264 - j) (by omega)
      rw [show 9264 - (9264 - j) = j from by omega] at h
      exact h
    exact absurd hj (by omega)
  exact cls_eq_one_of_checks hV cls (Store.get store) 9265 48326 Core.ok hpiv M hM hlu

/-- all columns of the store have class 1 -/
theorem store_one {V : Type*} [CommGroup V] (hV : ∀ x : V, x * x = 1) (cls : ℕ → V)
    (hrows : ∀ r, r ∈ allRows → RowValid cls r) :
    ∀ t, t < 62295 → cls (Store.get store t).1 = 1 := by
  have h1 := phase1_one hV cls hrows
  unfold allRows at hrows
  have hpiv : ∀ q, 48326 ≤ q → q < 62295 → PivotOK cls (idOnly (Store.get store)) q := by
    intro q hq1 hq2
    by_cases c_PB0 : q ≤ 50274
    · have h := pivChunk_sound cls (idOnly (Store.get store)) 50274 1949 PB0.rows PB0.trs (fun r hr => hrows r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hr))))))))))))))))))))))))))) PB0.ok (50274 - q) (by omega)
      rw [show 50274 - (50274 - q) = q from by omega] at h
      exact h
    by_cases c_PB1 : q ≤ 52277
    · have h := pivChunk_sound cls (idOnly (Store.get store)) 52277 2003 PB1.rows PB1.trs (fun r hr => hrows r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hr)))))))))))))))))))))))))))) PB1.ok (52277 - q) (by omega)
      rw [show 52277 - (52277 - q) = q from by omega] at h
      exact h
    by_cases c_PB2 : q ≤ 54290
    · have h := pivChunk_sound cls (idOnly (Store.get store)) 54290 2013 PB2.rows PB2.trs (fun r hr => hrows r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hr))))))))))))))))))))))))))))) PB2.ok (54290 - q) (by omega)
      rw [show 54290 - (54290 - q) = q from by omega] at h
      exact h
    by_cases c_PB3 : q ≤ 56340
    · have h := pivChunk_sound cls (idOnly (Store.get store)) 56340 2050 PB3.rows PB3.trs (fun r hr => hrows r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hr)))))))))))))))))))))))))))))) PB3.ok (56340 - q) (by omega)
      rw [show 56340 - (56340 - q) = q from by omega] at h
      exact h
    by_cases c_PB4 : q ≤ 58399
    · have h := pivChunk_sound cls (idOnly (Store.get store)) 58399 2059 PB4.rows PB4.trs (fun r hr => hrows r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hr))))))))))))))))))))))))))))))) PB4.ok (58399 - q) (by omega)
      rw [show 58399 - (58399 - q) = q from by omega] at h
      exact h
    by_cases c_PB5 : q ≤ 60470
    · have h := pivChunk_sound cls (idOnly (Store.get store)) 60470 2071 PB5.rows PB5.trs (fun r hr => hrows r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hr)))))))))))))))))))))))))))))))) PB5.ok (60470 - q) (by omega)
      rw [show 60470 - (60470 - q) = q from by omega] at h
      exact h
    by_cases c_PB6 : q ≤ 62294
    · have h := pivChunk_sound cls (idOnly (Store.get store)) 62294 1824 PB6.rows PB6.trs (fun r hr => hrows r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hr))))))))))))))))))))))))))))))))) PB6.ok (62294 - q) (by omega)
      rw [show 62294 - (62294 - q) = q from by omega] at h
      exact h
    exact absurd hq2 (by omega)
  exact cls_eq_one_of_pivots hV cls (Store.get store) 48326 62295 h1 hpiv

/-- all needed columns have class 1 -/
theorem needed_one {V : Type*} [CommGroup V] (hV : ∀ x : V, x * x = 1) (cls : ℕ → V)
    (hrows : ∀ r, r ∈ allRows → RowValid cls r) :
    ∀ i, i < 49110 → cls (needF i) = 1 := by
  have hall := store_one hV cls hrows
  intro i hi
  have hc : ∃ t, t < 62295 ∧ (Store.get store t).1 = needF i := by
    by_cases c_Cov0 : i ≤ 19999
    · have h := coverCheck_sound needF (Store.get store) 62295 19999 20000 1 Cov0.tps Cov0.ok (19999 - i) (by omega)
      rw [show 19999 - (19999 - i) = i from by omega] at h
      exact h
    by_cases c_Cov1 : i ≤ 39999
    · have h := coverCheck_sound needF (Store.get store) 62295 39999 20000 1 Cov1.tps Cov1.ok (39999 - i) (by omega)
      rw [show 39999 - (39999 - i) = i from by omega] at h
      exact h
    by_cases c_Cov2 : i ≤ 49109
    · have h := coverCheck_sound needF (Store.get store) 62295 49109 9110 1 Cov2.tps Cov2.ok (49109 - i) (by omega)
      rw [show 49109 - (49109 - i) = i from by omega] at h
      exact h
    exact absurd hi (by omega)
  exact cover_one cls (Store.get store) 62295 (needF i) hall hc
end Elkies28.Rel.F2D

#print axioms Elkies28.Rel.F2D.needed_one
