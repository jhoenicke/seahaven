// Web worker glue for the hand-written solver.
//
// This is the code `lean/Seahaven/Webassembly/Glue.lean` models: for each message
// {funcName, data, callbackId} it drops the message if `data` is longer than the 64-byte
// input buffer, otherwise writes `data` to address 0 and calls the export `funcName` with
// `data.length`.  For `solve` it posts `data` followed by the result back.  The module has
// no imports.
"use strict";

let solver = null;
let pending = [];

function handle(msg) {
    if (msg.funcName !== "initcard" && msg.funcName !== "solve") {
        return;
    }
    const data = Uint8Array.from(msg.data || []);
    if (data.length > 64) {
        return;
    }
    new Uint8Array(solver.memory.buffer).set(data, 0);
    const result = solver[msg.funcName](data.length);
    if (msg.funcName === "solve") {
        const response = new Uint8Array(data.length + 1);
        response.set(data);
        response[data.length] = result;
        postMessage({callbackId: msg.callbackId, finalResponse: true, data: response},
                    [response.buffer]);
    }
}

onmessage = (event) => {
    if (solver) {
        handle(event.data);
    } else {
        pending.push(event.data);
    }
};

fetch(new URL("solver.wasm", self.location.href))
    .then((response) => response.arrayBuffer())
    .then((bytes) => WebAssembly.instantiate(bytes, {}))
    .then((result) => {
        solver = result.instance.exports;
        const queued = pending;
        pending = [];
        queued.forEach(handle);
    });
