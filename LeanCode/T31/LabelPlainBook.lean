module
import all T31.Certificates.LabelnearA.LabelnearA
import all T31.Certificates.Labeledge.Labeledge1
public import T31.LabelLedger
public import T31.PlainDeletes
public import T31.Certificates.LabelFast.LabelFast0
public import T31.Certificates.LabelFast.LabelFast1
public import T31.Certificates.LabelFast.LabelFast2
public import T31.Certificates.LabelFast.LabelFast3
public import T31.Certificates.LabelFast.LabelFast4
public import T31.Certificates.LabelFast.LabelFast5
public import T31.Certificates.LabelFast.LabelFast6
public import T31.Certificates.LabelFast.LabelFast7
public import T31.Certificates.LabelFast.LabelFast8
public import T31.Certificates.LabelFast.LabelFast9
public import T31.Certificates.LabelFast.LabelFast10
public import T31.Certificates.LabelFast.LabelFast11
public import T31.Certificates.LabelFast.LabelFast12
public import T31.Certificates.LabelFast.LabelFast13
public import T31.Certificates.LabelFast.LabelFast14
public import T31.Certificates.LabelFast.LabelFast15
public import T31.Certificates.LabelFast.LabelFast16
public import T31.Certificates.LabelFast.LabelFast17
public import T31.Certificates.LabelFast.LabelFast18
public import T31.Certificates.LabelFast.LabelFast19
public import T31.Certificates.LabelFast.LabelFast20
public import T31.Certificates.LabelFast.LabelFast21
public import T31.Certificates.LabelFast.LabelFast22
public import T31.Certificates.LabelFast.LabelFast23
public import T31.Certificates.LabelFast.LabelFast24
public import T31.Certificates.LabelFast.LabelFast25
public import T31.Certificates.LabelFast.LabelFast26
public import T31.Certificates.LabelFast.LabelFast27
public import T31.Certificates.LabelFast.LabelFast28
public import T31.Certificates.LabelFast.LabelFast29
public import T31.Certificates.LabelFast.LabelFast30
public import T31.Certificates.LabelFast.LabelFast31
public import T31.Certificates.LabelFast.LabelFast32
public import T31.Certificates.LabelFast.LabelFast33
public import T31.Certificates.LabelFast.LabelFast34
public import T31.Certificates.LabelFast.LabelFast35
public import T31.LabelFastE

@[expose] public section

namespace T31.Labels.Book
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

def ordinaryRows : List (List Plain.Cert) := [dbFast0, dbFast1, dbFast2, dbFast3, dbFast4, dbFast5, dbFast6, dbFast7, dbFast8, dbFast9, dbFast10, dbFast11, dbFast12, dbFast13, dbFast14, dbFast15, dbFast16, dbFast17, dbFast18, dbFast19, dbFast20, dbFast21, dbFast22, dbFast23, dbFast24, dbFast25, dbFast26, dbFast27, dbFast28, dbFast29, dbFast30, dbFast31, dbFast32, dbFast33, dbFast34, dbFast35]
theorem ordinaryOK : ∀ l ∈ ordinaryRows, l.all (Plain.accept nearAPlain) = true :=
  check_cons passFast0 (check_cons passFast1 (check_cons passFast2 (check_cons passFast3 (check_cons passFast4 (check_cons passFast5 (check_cons passFast6 (check_cons passFast7 (check_cons passFast8 (check_cons passFast9 (check_cons passFast10 (check_cons passFast11 (check_cons passFast12 (check_cons passFast13 (check_cons passFast14 (check_cons passFast15 (check_cons passFast16 (check_cons passFast17 (check_cons passFast18 (check_cons passFast19 (check_cons passFast20 (check_cons passFast21 (check_cons passFast22 (check_cons passFast23 (check_cons passFast24 (check_cons passFast25 (check_cons passFast26 (check_cons passFast27 (check_cons passFast28 (check_cons passFast29 (check_cons passFast30 (check_cons passFast31 (check_cons passFast32 (check_cons passFast33 (check_cons passFast34 (check_cons passFast35 check_nil)))))))))))))))))))))))))))))))))))

def ordinaryCodes := codes Plain.Cert.code ordinaryRows
theorem ordinaryDeletes {s} (h : s ∈ ordinaryCodes) : Deletes nearA s :=
  codes_valid (fun _ u => Plain.deletes u) ordinaryOK h

def extraRows : List (List Plain.Cert) := [dbFastE]
theorem extraOK : ∀ l ∈ extraRows, l.all (Plain.accept edge1Plain) = true :=
  check_cons passFastE check_nil

def extraCodes := codes Plain.Cert.code extraRows
theorem extraDeletes {s} (h : s ∈ extraCodes) : Deletes edge1 s :=
  codes_valid (fun _ u => Plain.deletes u) extraOK h

end T31.Labels.Book

-- The local theorem audit includes private lemmas.
