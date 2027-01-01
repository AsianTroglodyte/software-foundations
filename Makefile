ROCQ ?= rocq
ROCQFLAGS = -Q . LF


Basics.vo: Basics.v
	$(ROCQ) compile $(ROCQFLAGS) $<

BasicsTest.vo: lf/BasicsTest.v Basics.vo
	$(ROCQ) compile $(ROCQFLAGS) -o $@ $<


Induction.vo: Induction.v
	$(ROCQ) compile $(ROCQFLAGS) $<

InductionTest.vo: lf/InductionTest.v Induction.v
	$(ROCQ) compile $(ROCQFLAGS) -o $@ $<

Lists.vo: Lists.v
	$(ROCQ) compile $(ROCQFLAGS) $<

Lists.vo: lf/Lists.v Lists.v
	$(ROCQ) compile $(ROCQFLAGS) -o $@ $<
