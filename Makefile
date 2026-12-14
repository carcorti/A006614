PYTHON ?= python3
KISSAT ?= kissat
BUILD_DIR ?= build
CFLAGS ?= -O2

.PHONY: all check sample reproduce lean
.DELETE_ON_ERROR:

all: $(BUILD_DIR)/drat-trim

$(BUILD_DIR)/drat-trim: check/drat-trim.c
	mkdir -p "$(@D)"
	$(CC) $(CPPFLAGS) $(CFLAGS) -std=gnu17 "$<" $(LDFLAGS) -UNDEBUG -o "$@"

check sample reproduce:
	PYTHONOPTIMIZE= $(PYTHON) -B verify.py "$@" "$(KISSAT)"

lean:
	ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 lean formal/Reduce.lean
	ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 lean formal/Pair113.lean
