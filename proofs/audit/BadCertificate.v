(* The negative control of the certificates of the four-limb sum (proofs/theories/certs/, checked
   by the virtual machine: docs/proofs/index.md, "The four-limb sum"). Each certificate file proves
   refutes base_cls pmin goal c = true for the list of steps c its string decodes to (cert_NAME), by
   computation with the decoder and the proved checker. Here the same check, on two of the smallest
   certificates, once as each file has it, accepted, then on three wrong certificates, refused
   (Fail: this file compiles only if each of those definitions fails): no step at all, the
   certificate of one goal used for another, and a certificate with its last step dropped. So a
   certificate that does not refute its goal makes the build fail, and the acceptance in the
   certificate files is the checker's, not that of every list of steps. *)
From Stdlib Require Import ZArith List.
From Kairn Require Import DlCheck AbsClauses AbsRefute.
From Kairn.certs Require Add44Cert_o3_2 Add44Cert_crit5.
Open Scope Z_scope.

Definition o3_2_cert := Add44Cert_o3_2.cert_o3_2.
Definition crit5_cert := Add44Cert_crit5.cert_crit5.

Definition o3_2_accepted : refutes base_cls 2 (o3_goal 99 100) o3_2_cert = true :=
  ltac:(vm_compute; reflexivity).
Definition crit5_accepted : refutes base_cls 2 (crit_goal 9 12) crit5_cert = true :=
  ltac:(vm_compute; reflexivity).

Fail Definition o3_2_empty : refutes base_cls 2 (o3_goal 99 100) nil = true :=
  ltac:(vm_compute; reflexivity).
Fail Definition o3_2_other_goal : refutes base_cls 2 (o3_goal 99 100) crit5_cert = true :=
  ltac:(vm_compute; reflexivity).
Fail Definition crit5_other_goal : refutes base_cls 2 (crit_goal 9 12) o3_2_cert = true :=
  ltac:(vm_compute; reflexivity).
Fail Definition o3_2_truncated :
  refutes base_cls 2 (o3_goal 99 100) (removelast o3_2_cert) = true :=
  ltac:(vm_compute; reflexivity).
Fail Definition crit5_truncated :
  refutes base_cls 2 (crit_goal 9 12) (removelast crit5_cert) = true :=
  ltac:(vm_compute; reflexivity).
