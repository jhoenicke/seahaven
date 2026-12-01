# static/solver.wasm is the hand-written module of lean/Seahaven/Webassembly/Code.lean
# (proved correct in lean/Seahaven/WebassemblyProof/Correct.lean); solver.c is the
# reference C implementation it follows.  Regenerate the binary (and run the differential
# test against the Lean model on 20 random deals) with:
../static/solver.wasm: ../lean/Seahaven/Webassembly/Code.lean
	cd ../wasm && lake build handtest && .lake/build/bin/handtest ../static/solver.wasm 20
