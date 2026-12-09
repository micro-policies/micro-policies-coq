.PHONY: coq clean

coq: RocqMakefile
	$(MAKE) -f RocqMakefile

RocqMakefile: _RocqProject
	rocq makefile -f _RocqProject -o RocqMakefile

clean:
	rm -f */*.vo */*.vos */*.vok */*.v.d */*.glob */*~ */.#* RocqMakefile RocqMakefile.conf
	rm -f */*/*.vo */*/*.v.d */*/*.glob
	$(MAKE) -C os clean

test: coq
	$(MAKE) -C sealing runtest

LIB=lib/*.v
COMMON=common/*.v
CONCRETE=concrete/*.v
SYMBOLIC=symbolic/*.v
SHARED=$(LIB) $(COMMON) $(CONCRETE) $(SYMBOLIC)

MEMSAFE=memory_safety/*.v
SEALING=sealing/*.v
COMPART=compartmentalization/*.v
CFI    =cfi/*.v
SPECIF=$(MEMSAFE) $(SEALING) $(COMPART) $(CFI)

# Further breaking it down for symbolic dir
SYM_DEF=symbolic/symbolic.v symbolic/exec.v
SYM_CON_PROOF=symbolic/backward.v symbolic/forward.v symbolic/refinement_common.v
HANDLER=symbolic/rules.v symbolic/fault_handler.v symbolic/int_32.v

REGEXP="s/([[:digit:]]+) ([[:digit:]]+)/scale=1; x=\(\1+\2\)\/1000; if(x<1) print 0; x/p"
PROCESS=grep total | tr -s ' ' | cut -d ' ' -f 2-3 | sed -rn $(REGEXP) | bc | tr '\n' 'k'

bc:
	@echo -n -e "%The shared/common/framework part\n\\\\newcommand{\\SHARED}{"
	@rocq wc $(SHARED) | $(PROCESS)
	@echo -n -e "}\n%The policy-specific parts\n\\\\newcommand{\\SPECIF}{"
	@rocq wc $(SPECIF) | $(PROCESS)
	@echo -n -e "}\n%The total\n\\\\newcommand{\\TOTAL}{"
	@rocq wc $(SHARED) $(SPECIF) | $(PROCESS)
	@echo "}"

	@echo "%%%%%%%%%%%%%%%%%%%%%%%%%%%"
	@echo -n -e "%Generic libraries\n\\\\newcommand{\\LIB}{"
	@rocq wc $(LIB) | $(PROCESS)
	@echo -n -e "}\n%Shared syntax and lemma used by all machines\n\\\\newcommand{\\COMMON}{"
	@rocq wc $(COMMON) | $(PROCESS)
	@echo -n -e "}\n%Concrete machine\n\\\\newcommand{\\CONCRETE}{"
	@rocq wc $(CONCRETE) | $(PROCESS)
	@echo -n -e "}\n%Everything else (symbolic dir)\n\\\\newcommand{\\SYMBOLIC}{"
	@rocq wc $(SYMBOLIC) | $(PROCESS)
	@echo "}"

	@echo "%%%%%%%%%%%%%%%%%%%%%%%%%%%"
	@echo -n -e "%Memory safety\n\\\\newcommand{\\MEMSAFE}{"
	@rocq wc $(MEMSAFE) | $(PROCESS)
	@echo -n -e "}\n%Dynamic sealing\n\\\\newcommand{\\SEALING}{"
	@rocq wc $(SEALING) | $(PROCESS)
	@echo -n -e "}\n%Compartmentalization\n\\\\newcommand{\\COMPART}{"
	@rocq wc $(COMPART) | $(PROCESS)
	@echo -n -e "}\n%Control Flow Integrity\n\\\\newcommand{\\CFI}{"
	@rocq wc $(CFI) | $(PROCESS)
	@echo "}"

	@echo "%%%%%%%%%%%%%%%%%%%%%%%%%%%"
	@echo -n -e "%The symbolic machine definition\n\\\\newcommand{\\SYMDEF}{"
	@rocq wc $(SYM_DEF) | $(PROCESS)
	@echo -n -e "}\n%The symbolic-concrete refinement proof\n\\\\newcommand{\\SYMCONPROOF}{"
	@rocq wc $(SYM_CON_PROOF) | $(PROCESS)
	@echo -n -e "}\n%The generic fault handler (or something like that)\n\\\\newcommand{\\HANDLER}{"
	@rocq wc $(HANDLER) | $(PROCESS)
	@echo "}"

EXCLUDE=--exclude=testing --exclude=.gitignore --exclude=compartmentalization/global-hint.el

dist: clean
	rm -f rm ../micropolicies.tar.gz
	tar czvf ../micropolicies.tar.gz . --transform 's/^\./micropolicies/' $(EXCLUDE)

DIR=../micropolicies-coq-anon

dist-anon: clean
	rm -dfr rm $(DIR) ../micropolicies-coq-anon.tar.gz
	cp -R . $(DIR)
	rm -dfr $(DIR)/.git
	perl -0777 -i -pe 's/Copyright.*Permission/Copyright Anonymized\n\nPermission/igs' $(DIR)/LICENSE
	perl -0777 -i -pe 's/Description.*Prerequisites/Prerequisites/igs' $(DIR)/README.md
	# Next command doesn't work for nested comments, please don't add any
	find $(DIR) -name '*.v' -exec perl -0777 -i -pe 's/\(\*.*?\*\)//igs' {} \;
	cd $(DIR); tar czvf ../micropolicies-coq-anon.tar.gz . --transform 's/^\./micropolicies-coq-anon/' $(EXCLUDE)

rocqide:
	rocqide -R . MicroPolicies

# The target `extract-DIR' extracts the Rocq code in `DIR' to Haskell code in
# `DIR/extracted/', using the file `DIR/extraction.v', which should import
# `extraction/extraction.v' and extract the definitions of interest.  See
# `extraction/extract.sh'.
extract-%: coq
	extraction/extract.sh $*
