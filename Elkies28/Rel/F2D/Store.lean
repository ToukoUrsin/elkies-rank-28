/-
Copyright 2026 Touko Ursin.
The Lean code, the encoding and the proofs in this file are released under the Apache License,
Version 2.0; see the files LICENSE and NOTICE.

GENERATED DATA.  This file is part of the F₂ elimination certificate, computed by this project from the
relation rows of Elkies28/Rel/Data (column ids and row combinations).  Most of those rows encode
relations taken from the data of Klagsbrun, Sherman and Weigandt (https://github.com/zevklagsbrun/ElkiesCurve),
which states no licence; see the section "Relation data" of README.md and the file NOTICE.
-/
import Elkies28.Rel.F2D.S0
import Elkies28.Rel.F2D.S1
import Elkies28.Rel.F2D.S2
import Elkies28.Rel.F2D.S3
import Elkies28.Rel.F2D.S4
import Elkies28.Rel.F2D.S5
import Elkies28.Rel.F2D.S6
import Elkies28.Rel.F2D.S7
import Elkies28.Rel.F2D.S8
import Elkies28.Rel.F2D.S9
import Elkies28.Rel.F2D.S10
import Elkies28.Rel.F2D.S11
import Elkies28.Rel.F2D.S12
import Elkies28.Rel.F2D.S13
import Elkies28.Rel.F2D.S14
import Elkies28.Rel.F2D.S15
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Elkies28.Rel.F2D
open Elkies28.F2
def store : Store := (.node (.node (.node (.node s0 s8) (.node s4 s12)) (.node (.node s2 s10) (.node s6 s14))) (.node (.node (.node s1 s9) (.node s5 s13)) (.node (.node s3 s11) (.node s7 s15))))
end Elkies28.Rel.F2D
