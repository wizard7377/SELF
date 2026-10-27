all: Makefile.rocq
	$(MAKE) -f Makefile.rocq
Makefile.rocq: _RocqProject
	rocq makefile -f _RocqProject -o $@
clean: Makefile.rocq
	$(MAKE) -f Makefile.rocq cleanall