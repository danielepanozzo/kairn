(* EXPERIMENT (experiments/expansion4/README.md, step E3): short constructors for the certificate data
   files (a theory step's clause is its cycle's literals). *)
From Stdlib Require Import ZArith List.
From E4 Require Import E3Dl.
Definition T (id : positive) (cyc : list Z) : step := Theory id cyc cyc.
Definition R (id : positive) (cl : list Z) (hints : list positive) : step := Rup id cl hints.
