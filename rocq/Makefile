SOURCES = $(wildcard src/*.v) $(wildcard src/**/*.v)
OPAM ?= opam exec -- 
all: Makefile.rocq
	$(OPAM) $(MAKE) -f Makefile.rocq
Makefile.rocq: _RocqProject
	$(OPAM) rocq makefile --rocq-package LF -f _RocqProject -o $@
clean-src: Makefile.rocq
	$(OPAM) $(MAKE) -f Makefile.rocq cleanall

clean: clean-src Makefile.rocq
	rm -f Makefile.rocq