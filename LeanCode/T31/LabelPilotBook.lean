module
public import T31.LabelLedger
public import T31.Certificates.LabelMix.LabelMix0
public import T31.Certificates.LabelMix.LabelMix1
public import T31.Certificates.LabelMix.LabelMix2
public import T31.Certificates.LabelMix.LabelMix3
public import T31.Certificates.LabelMix.LabelMix4
public import T31.Certificates.LabelMix.LabelMix5
public import T31.Certificates.LabelMix.LabelMix6
public import T31.Certificates.LabelMix.LabelMix7
public import T31.Certificates.LabelMix.LabelMix8
public import T31.Certificates.LabelMix.LabelMix9
public import T31.Certificates.LabelLate.LabelLate0
import all T31.Certificates.LabelLate.LabelLate0
public import T31.Certificates.LabelLate.LabelLate1
import all T31.Certificates.LabelLate.LabelLate1
public import T31.Certificates.LabelLate.LabelLate2
import all T31.Certificates.LabelLate.LabelLate2
public import T31.Certificates.LabelLate.LabelLate3
import all T31.Certificates.LabelLate.LabelLate3
public import T31.Certificates.LabelLate.LabelLate4
import all T31.Certificates.LabelLate.LabelLate4
public import T31.Certificates.LabelLate.LabelLate5
import all T31.Certificates.LabelLate.LabelLate5
public import T31.Certificates.LabelLate.LabelLate6
import all T31.Certificates.LabelLate.LabelLate6
public import T31.Certificates.LabelLate.LabelLate7
import all T31.Certificates.LabelLate.LabelLate7
public import T31.Certificates.LabelLate.LabelLate8
import all T31.Certificates.LabelLate.LabelLate8
public import T31.Certificates.LabelLate.LabelLate9
import all T31.Certificates.LabelLate.LabelLate9

@[expose] public section

namespace T31.Labels.Book
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

def pilotRows : List (List Record) := [dbMix0, dbMix1, dbMix2, dbMix3, dbMix4, dbMix5, dbMix6, dbMix7, dbMix8, dbMix9, dbLate0, dbLate1, dbLate2, dbLate3, dbLate4, dbLate5, dbLate6, dbLate7, dbLate8, dbLate9]
theorem pilotOK : ∀ l ∈ pilotRows, l.all (accept nearA) = true :=
  check_cons passMix0 (check_cons passMix1 (check_cons passMix2 (check_cons passMix3 (check_cons passMix4 (check_cons passMix5 (check_cons passMix6 (check_cons passMix7 (check_cons passMix8 (check_cons passMix9 (check_cons passLate0 (check_cons passLate1 (check_cons passLate2 (check_cons passLate3 (check_cons passLate4 (check_cons passLate5 (check_cons passLate6 (check_cons passLate7 (check_cons passLate8 (check_cons passLate9 check_nil)))))))))))))))))))

def pilotCodes := codes Record.code pilotRows
theorem pilotDeletes {s} (h : s ∈ pilotCodes) : Deletes nearA s :=
  codes_valid (fun _ u => deletes u) pilotOK h

end T31.Labels.Book

-- The local theorem audit includes private lemmas.
