import Seahaven.Wasm.Func6Main
import Seahaven.Wasm.Func6DrainLoop
import Seahaven.Wasm.SolveAssembly

/-!
# Func 6 meets its contract, and func 8 without the contract hypothesis

`func6_meets_contract`: `Func6Main.func6_contract` with its drain hypothesis discharged by
`Func6Drain.drain_sim6`.  `solve_sim'` / `solve_response'`: `SolveAssembly.solve_sim` /
`solve_response` with the func 6 contract discharged; what is left are the module facts and
the entry state.
-/

namespace Wasm.Func6Final

open Wasm SolverLayout Solver SolverSpec Func6Contract ResSim

/-- **Func 6 meets its contract**, given only the module facts it uses. -/
theorem func6_meets_contract {σ} (env : Env σ) (himp : env.module.imports.length = 2)
    (hfun2 : env.module.funcs[0]? = some SolverCode.func2)
    (hty2 : env.module.types[2]? = some ⟨[.i32, .i32], [.i32]⟩)
    (hfun6 : env.module.funcs[4]? = some SolverCode.func6)
    (hty0 : env.module.types[0]? = some ⟨[.i32], [.i32]⟩) : Contract env :=
  Func6Main.func6_contract env himp hfun2 hty2 hfun6 hty0 Func6Drain.drain_sim6

/-- `SolveAssembly.solve_sim` without the func 6 contract hypothesis. -/
theorem solve_sim' (env : Env Emscripten.HostState)
    (hhost : env.host = Emscripten.host env.module) (himp : env.module.imports.length = 2)
    (hi1 : env.module.imports[1]? = some ⟨"a", "b", 1⟩)
    (hty0 : env.module.types[0]? = some ⟨[.i32], [.i32]⟩)
    (hty1 : env.module.types[1]? = some ⟨[.i32, .i32], []⟩)
    (hty2 : env.module.types[2]? = some ⟨[.i32, .i32], [.i32]⟩)
    (hfun2 : env.module.funcs[0]? = some SolverCode.func2)
    (hfun6 : env.module.funcs[4]? = some SolverCode.func6)
    (hfun8 : env.module.funcs[6]? = some SolverCode.func8)
    (st : Store Emscripten.HostState) (g g'' : Globals) (pk : Vector UInt8 11) (r : UInt8)
    (SP e len : Nat)
    (H : (solve pk).run g = .ok r g'')
    (hwf : WellFormedLayout g) (hpk : ValidDepths pk)
    (hreal : ∀ q dd (hq : q < 10) (hd : dd < 5),
      1 ≤ ((g.pos2card[q]'hq)[dd]'hd).toNat ∧ ((g.pos2card[q]'hq)[dd]'hd).toNat < 64)
    (hglob : GlobalsAt st.mem g) (htab : TablesAt st.mem)
    (hSPg : st.globals = #[.i32 (BitVec.ofNat 32 SP)])
    (hSP : 2101896 ≤ SP) (hSP2 : SP ≤ 2164848) (he : SP ≤ e) (he2 : e + 11 ≤ st.mem.size)
    (hsz : st.mem.size < 2 ^ 32) (hlen : len < 2 ^ 32)
    (hpkM : ∀ i (hi : i < 11), st.mem.get! (e + i) = pk[i]) :
    ∃ M' : ByteArray,
      Calls env 8 [.i32 (BitVec.ofNat 32 e), .i32 (BitVec.ofNat 32 len)] st
        ([], { st with mem := M', host := posted st.host (pk.toList ++ [r]) }) ∧
      M'.size = st.mem.size ∧ HashAt M' g''.hashmap ∧ LayoutAt M' g ∧ TablesAt M' ∧
      ∀ a, a < 1472 ∨ (2098624 ≤ a ∧ a < 2098804) ∨ (2098812 ≤ a ∧ a < 2099400) ∨ SP ≤ a →
        M'.get! a = st.mem.get! a :=
  SolveAssembly.solve_sim env (func6_meets_contract env himp hfun2 hty2 hfun6 hty0) hhost himp hi1
    hty0 hty1 hty2 hfun2 hfun6 hfun8 st g g'' pk r SP e len H hwf hpk hreal hglob htab hSPg hSP hSP2
    he he2 hsz hlen hpkM

/-- `SolveAssembly.solve_response` without the func 6 contract hypothesis: every terminating
run of func 8 answers `pk ++ [r]`. -/
theorem solve_response' (env : Env Emscripten.HostState)
    (hhost : env.host = Emscripten.host env.module) (himp : env.module.imports.length = 2)
    (hi1 : env.module.imports[1]? = some ⟨"a", "b", 1⟩)
    (hty0 : env.module.types[0]? = some ⟨[.i32], [.i32]⟩)
    (hty1 : env.module.types[1]? = some ⟨[.i32, .i32], []⟩)
    (hty2 : env.module.types[2]? = some ⟨[.i32, .i32], [.i32]⟩)
    (hfun2 : env.module.funcs[0]? = some SolverCode.func2)
    (hfun6 : env.module.funcs[4]? = some SolverCode.func6)
    (hfun8 : env.module.funcs[6]? = some SolverCode.func8)
    (st : Store Emscripten.HostState) (g g'' : Globals) (pk : Vector UInt8 11) (r : UInt8)
    (SP e len : Nat)
    (H : (solve pk).run g = .ok r g'')
    (hwf : WellFormedLayout g) (hpk : ValidDepths pk)
    (hreal : ∀ q dd (hq : q < 10) (hd : dd < 5),
      1 ≤ ((g.pos2card[q]'hq)[dd]'hd).toNat ∧ ((g.pos2card[q]'hq)[dd]'hd).toNat < 64)
    (hglob : GlobalsAt st.mem g) (htab : TablesAt st.mem)
    (hSPg : st.globals = #[.i32 (BitVec.ofNat 32 SP)])
    (hSP : 2101896 ≤ SP) (hSP2 : SP ≤ 2164848) (he : SP ≤ e) (he2 : e + 11 ≤ st.mem.size)
    (hsz : st.mem.size < 2 ^ 32) (hlen : len < 2 ^ 32)
    (hpkM : ∀ i (hi : i < 11), st.mem.get! (e + i) = pk[i])
    (f : Nat) (res : List Val) (st' : Store Emscripten.HostState)
    (hrun : invoke env f 8 [.i32 (BitVec.ofNat 32 e), .i32 (BitVec.ofNat 32 len)] st = .ok (res, st')) :
    res = [] ∧ st'.globals = st.globals ∧
      st'.host.responses = (pk.toList ++ [r]) :: st.host.responses :=
  SolveAssembly.solve_response env (func6_meets_contract env himp hfun2 hty2 hfun6 hty0) hhost himp
    hi1 hty0 hty1 hty2 hfun2 hfun6 hfun8 st g g'' pk r SP e len H hwf hpk hreal hglob htab hSPg hSP
    hSP2 he he2 hsz hlen hpkM f res st' hrun

end Wasm.Func6Final
