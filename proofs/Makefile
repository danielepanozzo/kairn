# make -C proofs          build every proof, then run the axiom audit
# make -C proofs build    build only
# make -C proofs audit    audit only (builds first)
# make -C proofs gen      only the generated model and statement files and what they import
# make -C proofs certificates   only the certificates of the four-limb sum and what they import
# make -C proofs clean
#
# Needs `rocq` (Rocq 9.x) with Flocq 4.2 on the PATH, and python3.
# Parallel build: make -C proofs -j N.

ROCQ   ?= rocq
PYTHON ?= python3

# The library paths are those of _CoqProject, so that the audit files see the same names.
LIBS   := $(shell grep -E '^-[QR] ' _CoqProject)
# Every file of the build: these are the "proof files" that the text scan reads.
VFILES := $(shell grep -E '\.v$$' _CoqProject)
AUDIT  := audit/audit.py
ALLOWED := audit/allowed_axioms.txt

all: audit

Makefile.rocq: _CoqProject
	$(ROCQ) makefile -f _CoqProject -o Makefile.rocq

build: Makefile.rocq
	+$(MAKE) --no-print-directory -f Makefile.rocq

audit: build
	@echo "== text scan of the proof files"
	@$(PYTHON) $(AUDIT) scan $(VFILES)
	@echo "== assumptions of every theorem that establishes a generated statement"
	@$(ROCQ) compile $(LIBS) gen/Audit.v > audit/Audit.out
	@$(PYTHON) $(AUDIT) assumptions gen/Audit.v audit/Audit.out $(ALLOWED)
	@echo "== assumptions of the theorems that the generated audits do not list (audit/HandAudit.v)"
	@$(ROCQ) compile $(LIBS) -Q audit KairnAudit audit/HandAudit.v > audit/HandAudit.out
	@$(PYTHON) $(AUDIT) assumptions audit/HandAudit.v audit/HandAudit.out $(ALLOWED)
	@echo "== negative control: a false theorem closed with Admitted must be rejected"
	@if $(PYTHON) $(AUDIT) scan audit/Bad.v; \
	  then echo "  ERROR: the text scan accepted audit/Bad.v"; exit 1; \
	  else echo "  rejected by the text scan, as it must be"; fi
	@$(ROCQ) compile -Q audit KairnAudit audit/Bad.v > audit/Bad.out
	@if $(PYTHON) $(AUDIT) assumptions audit/Bad.v audit/Bad.out $(ALLOWED); \
	  then echo "  ERROR: the assumption check accepted audit/Bad.v"; exit 1; \
	  else echo "  rejected by the assumption check, as it must be"; fi
	@echo "== assumptions of the IEEE-model theorem of every kernel of the extended domain"
	@$(ROCQ) compile $(LIBS) gen/IeeeAudit.v > audit/IeeeAudit.out
	@if grep -q "Print Assumptions" gen/IeeeAudit.v; \
	  then $(PYTHON) $(AUDIT) assumptions gen/IeeeAudit.v audit/IeeeAudit.out $(ALLOWED); \
	  else echo "  none yet"; fi
	@echo "== assumptions of the theorem of every kernel of the round-up interval"
	@$(ROCQ) compile $(LIBS) gen/UpwardAudit.v > audit/UpwardAudit.out
	@if grep -q "Print Assumptions" gen/UpwardAudit.v; \
	  then $(PYTHON) $(AUDIT) assumptions gen/UpwardAudit.v audit/UpwardAudit.out $(ALLOWED); \
	  else echo "  none yet"; fi
	@echo "== audit passed"

# The generated model and statement files and the files they import. (gen/Audit.v, gen/IeeeAudit.v
# and gen/UpwardAudit.v name the theorems, so they need the whole build: the audit compiles them.)
GENERATED := gen/Model.vo gen/Statements.vo gen/IeeeModel.vo gen/IeeeStatements.vo gen/FoldModel.vo \
             gen/FoldStatements.vo gen/IeeeFoldModel.vo gen/IeeeFoldStatements.vo gen/IeeeWith.vo \
             gen/UpwardModel.vo gen/UpwardStatements.vo

gen: Makefile.rocq
	+$(MAKE) --no-print-directory -f Makefile.rocq $(GENERATED)

# The certificates of the sum and the difference of four limbs (docs/proofs/index.md, "The
# four-limb sum"), 21 files that Rocq's virtual machine decodes and checks.
CERTIFICATES := $(patsubst %.v,%.vo,$(filter theories/certs/%,$(VFILES)))
certificates: Makefile.rocq
	+$(MAKE) --no-print-directory -f Makefile.rocq $(CERTIFICATES)

clean:
	@if [ -f Makefile.rocq ]; then $(MAKE) --no-print-directory -f Makefile.rocq cleanall; fi
	rm -f gen/IeeeAudit.vo* gen/IeeeAudit.glob gen/.IeeeAudit.aux
	rm -f Makefile.rocq Makefile.rocq.conf .Makefile.rocq.d audit/*.out audit/*.vo audit/*.vok audit/*.vos audit/*.glob audit/.*.aux

.PHONY: all build audit gen certificates clean

# The two-limb round-up interval (docs/developer/design/upward-multi.md, "Statements"): its generated
# model and statements among the generated files, and the audit of the theorems of its statements,
# a prerequisite of audit (it runs before audit's own steps).
GENERATED += gen/Upward2Model.vo gen/Upward2Statements.vo
audit: audit-upward2
audit-upward2: build
	@echo "== assumptions of the theorem of every two-limb kernel of the round-up interval"
	@$(ROCQ) compile $(LIBS) gen/Upward2Audit.v > audit/Upward2Audit.out
	@if grep -q "Print Assumptions" gen/Upward2Audit.v; \
	  then $(PYTHON) $(AUDIT) assumptions gen/Upward2Audit.v audit/Upward2Audit.out $(ALLOWED); \
	  else echo "  none yet"; fi
.PHONY: audit-upward2

# The four-limb round-up interval (docs/developer/design/upward-k.md, "Claims", stage 1): its
# generated model and statements among the generated files, and the audit of the theorems of its
# statements (all 27 proved: 21, and the six exact operations of stage S1), a prerequisite of audit.
GENERATED += gen/Upward4Model.vo gen/Upward4Statements.vo
audit: audit-upward4
audit-upward4: build
	@echo "== assumptions of the theorem of every four-limb kernel of the round-up interval"
	@$(ROCQ) compile $(LIBS) gen/Upward4Audit.v > audit/Upward4Audit.out
	@if grep -q "Print Assumptions" gen/Upward4Audit.v; \
	  then $(PYTHON) $(AUDIT) assumptions gen/Upward4Audit.v audit/Upward4Audit.out $(ALLOWED); \
	  else echo "  none yet"; fi
.PHONY: audit-upward4

# The round-up interval of k limbs, for every k (docs/developer/design/upward-k.md, "Every number
# of limbs"): its generated model and statements among the generated files; the audit of the
# theorems of its statements, at binary64 and binary32 for every k and, for the products, at the
# tested k and at binary32's largest k; and the negative control of that boundary (the next k must
# be refused), a prerequisite of audit.
GENERATED += gen/UpwardKModel.vo gen/UpwardKStatements.vo
audit: audit-upwardk
audit-upwardk: build
	@echo "== assumptions of the theorem of every kernel of the round-up interval of k limbs"
	@$(ROCQ) compile $(LIBS) gen/UpwardKAudit.v > audit/UpwardKAudit.out
	@$(PYTHON) $(AUDIT) assumptions gen/UpwardKAudit.v audit/UpwardKAudit.out $(ALLOWED)
	@echo "== negative control: the products' condition at binary32 holds at k = 2049, not at k = 2050"
	@# The file compiles only if the instance at 2049 is accepted and the one at 2050, under Fail,
	@# refused (Rocq stops with "The command has not failed!" otherwise).
	@$(ROCQ) compile $(LIBS) -Q audit KairnAudit audit/UpwardKBoundary.v > audit/UpwardKBoundary.out
	@echo "  k = 2049 accepted, k = 2050 refused, as they must be"
.PHONY: audit-upwardk

# The sum and the difference of four limbs (docs/proofs/index.md, "The four-limb sum"): the
# negative control of the certificates their proof rests on, a prerequisite of audit. The file
# compiles only if the proved checker accepts two certificates as their files have them and refuses
# five wrong ones (no step, another goal's certificate, the last step dropped).
audit: audit-certificates
audit-certificates: build
	@echo "== negative control: the checker of the four-limb sum's certificates refuses wrong ones"
	@$(ROCQ) compile $(LIBS) -Q audit KairnAudit audit/BadCertificate.v > audit/BadCertificate.out
	@echo "  two certificates accepted, five wrong ones refused, as they must be"
.PHONY: audit-certificates

# The negative control of the primitives that the assumption check allows to the theorems of those
# certificates alone (audit/audit.py, CERTIFICATE_PRIMITIVES and CERTIFICATE_THEOREMS), a
# prerequisite of audit: of three theorems with the same two primitives, the one listed is accepted,
# the one listed with an axiom not allowed is rejected, and the one not listed is rejected.
audit: audit-primitives
audit-primitives:
	@echo "== negative control: the primitives of the certificates are allowed to the listed theorems alone"
	@$(ROCQ) compile -Q audit KairnAudit audit/BadPrimitives.v > audit/BadPrimitives.out
	@if $(PYTHON) $(AUDIT) assumptions audit/BadPrimitives.v audit/BadPrimitives.out $(ALLOWED) \
	    > audit/BadPrimitives.audit.out; \
	  then echo "  ERROR: the assumption check accepted audit/BadPrimitives.v"; exit 1; fi
	@if grep -Eq '^  ok +listed_primitives_only:' audit/BadPrimitives.audit.out \
	    && grep -Eq '^  REJECTED +listed_extra_axiom:' audit/BadPrimitives.audit.out \
	    && grep -Eq '^  REJECTED +unlisted_primitive:' audit/BadPrimitives.audit.out; \
	  then echo "  the listed theorem accepted, the listed one with an axiom and the unlisted one rejected, as they must be"; \
	  else echo "  ERROR: not the three verdicts expected"; cat audit/BadPrimitives.audit.out; exit 1; fi
.PHONY: audit-primitives
