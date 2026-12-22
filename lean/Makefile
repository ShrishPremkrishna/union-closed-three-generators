# Direct build against a prebuilt Mathlib, compiling only what changed.
#   make LEAN_PACKAGE_DIR=/path/to/.lake/packages
# Without a prebuilt Mathlib use `lake exe cache get && lake build`.
LEAN ?= $(shell command -v lean || echo $(HOME)/.elan/bin/lean)
OUT := .lake/direct
EMPTY :=
SPACE := $(EMPTY) $(EMPTY)
LIBS := $(subst $(SPACE),:,$(wildcard $(LEAN_PACKAGE_DIR)/*/.lake/build/lib/lean))
FLAGS := -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 $(if $(WERROR),-DwarningAsError=true)
MODULES := $(patsubst UnionClosed/%.lean,%,$(wildcard UnionClosed/*.lean))
o = $(patsubst %,$(OUT)/UnionClosed/%.olean,$(1))

all: $(call o,$(MODULES))
$(OUT)/UnionClosed/%.olean: UnionClosed/%.lean
	@test -n "$(LEAN_PACKAGE_DIR)" || { echo "set LEAN_PACKAGE_DIR"; exit 1; }
	@mkdir -p $(OUT)/UnionClosed
	@LEAN_PATH="$(OUT):$(LIBS)" "$(LEAN)" "+$$(cat lean-toolchain)" $(FLAGS) -o $@ $<
	@echo "built $*"

$(call o,Local): $(call o,Dual)
$(call o,Knill Blame): $(call o,Local)
$(call o,Three): $(call o,Blame)
$(call o,Primal): $(call o,Dual)
$(call o,Main): $(call o,Knill Three Primal Statement)
$(call o,Audit): $(call o,Main)
.PHONY: all
