
'use strict';

// Shortcut para mas madaling ma-access yung HTML elements gamit ang kanilang ID
const $ = id => document.getElementById(id);

// Small delay para hindi mag-freeze yung browser habang tumatakbo ang calculations
const tick = () => new Promise(r => setTimeout(r, 0));

// Dito sine-save yung generated tables para magamit din sa CSV export
const tables = {};

// Cache para hindi na ulit i-compute yung reference solution kung nagamit na
const refCache = {};


// Kinukuha yung mga input values na kailangan ng SIRS model
const params = () => ({
    beta: +$('beta').value, gamma: +$('gamma').value, omega: +$('omega').value,
    S0: +$('S0').value, I0: +$('I0').value, R0: +$('R0').value, Tmax: +$('tmax').value
});

// Function para i-format yung numbers gamit ang exponential notation
const fmt = (x, d = 4) => Number.isFinite(x) ? x.toExponential(d) : 'n/a';

// Function para i-format yung numbers gamit ang fixed decimal places
const fix = (x, d = 4) => Number.isFinite(x) ? x.toFixed(d) : 'n/a';


// ---------- Analytical Equilibrium and Hopf Threshold ----------

// Kinukuha yung equilibrium values at theoretical Hopf critical delay ng SIRS model
function analytic(p) {
    const Ss = p.gamma / p.beta, Is = p.omega * (1 - Ss) / (p.gamma + p.omega), Rs = 1 - Ss - Is;
    const bi = p.beta * Is, a1 = bi + p.omega + p.gamma, a0 = p.gamma * (bi + p.omega) + p.omega * bi;
    const b1 = -p.gamma, b0 = -p.gamma * p.omega;
    const c = a1 * a1 - 2 * a0 - b1 * b1, d = a0 * a0 - b0 * b0, disc = c * c - 4 * d;
    let W = NaN, tc = NaN;

    // Kinukuha yung Hopf frequency at critical delay kung may valid positive real root
    if (disc >= 0) {
        const w2 = (-c + Math.sqrt(disc)) / 2;
        if (w2 > 0) {
            W = Math.sqrt(w2);
            const den = b0 * b0 + b1 * b1 * w2;
            const co = (b0 * (w2 - a0) - a1 * b1 * w2) / den;
            const si = (b1 * W * (w2 - a0) + a1 * b0 * W) / den;
            let ang = Math.atan2(si, co);
            if (ang < 0) ang += 2 * Math.PI;
            tc = ang / W;
        }
    }

    // Ginagamit yung manual critical delay kung may inilagay na override value
    const derived = tc, o = parseFloat($('tcover').value);
    if (Number.isFinite(o)) tc = o;
    return { Ss, Is, Rs, W, tc, derived };
}

// Ipinapakita yung computed equilibrium values at Hopf information sa webpage
function showAnalytic() {
    const a = analytic(params());
    $('analytic').textContent = `Endemic equilibrium S* = ${fix(a.Ss, 4)}, I* = ${fix(a.Is, 6)}, R* = ${fix(a.Rs, 6)}. ` +
        (Number.isFinite(a.derived)
            ? `Derived Hopf frequency Ω = ${fix(a.W, 5)} rad/day, τc = ${fix(a.derived, 4)} days.`
            : 'The frequency equation Ω⁴ + cΩ² + d = 0 has no positive real root for these parameters, so no Hopf threshold is derived.') +
        (Number.isFinite(a.tc) && !Number.isFinite(a.derived) ? ` Using τc override = ${a.tc} days.` : '');
}


// ---------- Solver (Forward Euler DDE / RK4 DDE) ----------

/*
    Main simulation function para sa Forward Euler at RK4 DDE solvers.
    Ginagamit nito yung stored history ng infected population para makuha
    yung delayed values. Gumagamit din ng cubic Hermite interpolation
    kapag kailangan ng value sa pagitan ng dalawang time steps.
    Kapag mas bago naman yung requested time kaysa sa latest stored value,
    linear extrapolation muna ang ginagamit.
*/
function simulate(p, tau, h, solver, full) {
    const n = Math.round(p.Tmax / h);
    const I = new Float64Array(n + 1), D = new Float64Array(n + 1);
    const Sa = full ? new Float64Array(n + 1) : null, Ra = full ? new Float64Array(n + 1) : null;
    const { beta, gamma, omega } = p;
    let S = p.S0, Iv = p.I0, R = p.R0, k = 0, bad = false;

    // Sine-save yung initial infected value at optional S at R values
    I[0] = Iv; if (full) { Sa[0] = S; Ra[0] = R; }

    // Kinukuha yung delayed infected value gamit ang stored history at interpolation
    const del = s => {
        if (s <= 0) return p.I0;
        const x = s / h, i = Math.floor(x);
        if (i >= k) return I[k] + D[k] * (s - k * h);
        const u = x - i, u2 = u * u, u3 = u2 * u;
        return (2 * u3 - 3 * u2 + 1) * I[i] + (u3 - 2 * u2 + u) * h * D[i] +
            (-2 * u3 + 3 * u2) * I[i + 1] + (u3 - u2) * h * D[i + 1];
    };

    // Main loop na nagko-compute ng S, I, at R values sa bawat time step
    for (k = 0; k < n; k++) {
        const t = k * h;
        D[k] = k > 0 ? D[k - 1] : 0;
        const Id0 = del(t - tau);
        const dI1 = beta * S * Id0 - gamma * Iv;
        D[k] = dI1;
        const dS1 = -beta * S * Id0 + omega * R, dR1 = gamma * Iv - omega * R;
        let S2, I2, R2;

        // Forward Euler method: isang calculation step para makuha yung next values
        if (solver === 'euler') {
            S2 = S + h * dS1; I2 = Iv + h * dI1; R2 = R + h * dR1;
        } else {

            // RK4 method: gumagamit ng apat na slope calculations para mas accurate yung result
            const Ih = del(t + h / 2 - tau), hh = h / 2;
            let s_ = S + hh * dS1, i_ = Iv + hh * dI1, r_ = R + hh * dR1;
            const dS2 = -beta * s_ * Ih + omega * r_, dI2 = beta * s_ * Ih - gamma * i_, dR2 = gamma * i_ - omega * r_;
            s_ = S + hh * dS2; i_ = Iv + hh * dI2; r_ = R + hh * dR2;
            const dS3 = -beta * s_ * Ih + omega * r_, dI3 = beta * s_ * Ih - gamma * i_, dR3 = gamma * i_ - omega * r_;
            const If = del(t + h - tau);
            s_ = S + h * dS3; i_ = Iv + h * dI3; r_ = R + h * dR3;
            const dS4 = -beta * s_ * If + omega * r_, dI4 = beta * s_ * If - gamma * i_, dR4 = gamma * i_ - omega * r_;

            // Pinagsasama yung apat na slopes para makuha yung next values gamit ang RK4 formula
            S2 = S + h / 6 * (dS1 + 2 * dS2 + 2 * dS3 + dS4);
            I2 = Iv + h / 6 * (dI1 + 2 * dI2 + 2 * dI3 + dI4);
            R2 = R + h / 6 * (dR1 + 2 * dR2 + 2 * dR3 + dR4);
        }

        // Ina-update yung current values pagkatapos ng bawat time step
        S = S2; Iv = I2; R = R2;
        I[k + 1] = Iv; if (full) { Sa[k + 1] = S; Ra[k + 1] = R; }

        // Chine-check kung valid pa yung population values para maiwasan ang invalid simulation results
        if (!(S >= 0 && S <= 1 && Iv >= 0 && Iv <= 1 && R >= 0 && R <= 1)) { bad = true; k++; break; } // divergence guard
    }

    // Ibinabalik yung computed values at simulation information
    return { I, D, S: Sa, R: Ra, n: k, h, bad };
}

// Kinaklasipika kung stable, sustained oscillation, o unstable yung simulation result
function classify(res, p) {
    if (res.bad) return { cls: 'unstable', A: NaN };
    let mx = -Infinity, mn = Infinity;

    // Kinukuha yung maximum at minimum infected values sa last 40% ng simulation
    for (let i = Math.round(0.6 * p.Tmax / res.h); i <= res.n; i++) {
        if (res.I[i] > mx) mx = res.I[i];
        if (res.I[i] < mn) mn = res.I[i];
    }

    // Kinukuha yung oscillation amplitude at ina-assign yung stability classification
    const A = mx - mn;
    return { cls: A >= 1e-4 ? 'sustained' : 'equilibrium', A };
}

// Kinocompute yung RMSE at maximum absolute error ng simulation laban sa reference solution
function errors(res, ref) {
    let s = 0, m = 0;

    // Kinukumpara yung infected values ng dalawang results sa bawat time step
    for (let i = 0; i <= res.n; i++) {
        const pos = i * res.h / ref.h, j = Math.min(Math.floor(pos + 1e-9), ref.n - 1), f = pos - j;
        const e = res.I[i] - (ref.I[j] * (1 - f) + ref.I[j + 1] * f);
        s += e * e; if (Math.abs(e) > m) m = Math.abs(e);
    }

    // Ibinabalik yung RMSE at maximum error
    return { rmse: Math.sqrt(s / (res.n + 1)), max: m };
}

// Kinukuha yung RK4 reference solution at sine-save ito sa cache para hindi paulit-ulit ang computation
async function getRef(p, tau, status) {
    const hr = +$('href').value, key = JSON.stringify([p, tau, hr]);
    if (!refCache[key]) {
        status.textContent = `Computing RK4 reference (h = ${hr})...`; await tick();
        refCache[key] = simulate(p, tau, hr, 'rk4', false);
        refCache[key].cls = classify(refCache[key], p).cls;
    }
    return refCache[key];
}


// ---------- Rendering Helpers ----------

// Gumagawa ng HTML badge para madaling makita kung anong stability class ang result
const badge = c => `<span class="${c === 'equilibrium' ? 'ok' : c === 'sustained' ? 'mid' : 'bad'}">${c}</span>`;

// Gumagawa ng pass o fail label depende sa result ng condition
const pass = b => `<span class="${b ? 'ok' : 'bad'}">${b ? 'pass' : 'fail'}</span>`;

// Gumagawa at nagpapakita ng table gamit yung headers at rows na galing sa simulation
function renderTable(id, headers, rows) {
    tables[id] = { headers, rows: rows.map(r => r.map(c => String(c).replace(/<[^>]+>/g, ''))) };
    $(id + '-table').innerHTML = '<table><thead><tr>' + headers.map(h => `<th>${h}</th>`).join('') +
        '</tr></thead><tbody>' + rows.map(r => '<tr>' + r.map(c => `<td>${c}</td>`).join('') + '</tr>').join('') + '</tbody></table>';
}

// Nag-e-export ng generated table data bilang CSV file na pwedeng i-download
function exportCSV(id) {
    const t = tables[id]; if (!t) return;
    const esc = v => `"${String(v).replace(/"/g, '""')}"`;
    const csv = [t.headers, ...t.rows].map(r => r.map(esc).join(',')).join('\n');
    const a = document.createElement('a');
    a.href = URL.createObjectURL(new Blob([csv], { type: 'text/csv' }));
    a.download = `sirs-dde-${id}.csv`; a.click(); URL.revokeObjectURL(a.href);
}

// Binibigay yung readable name ng solver depende sa selected method
const solverName = s => s === 'rk4' ? 'RK4 DDE' : 'Forward Euler DDE';


// ---------- Plot ----------

// Gumagawa ng graph para makita yung changes sa Susceptible, Infected, at Recovered populations
function plot(res, p) {
    const cv = $('plot'), dpr = window.devicePixelRatio || 1, W = cv.clientWidth, H = 340;
    cv.width = W * dpr; cv.height = H * dpr;
    const g = cv.getContext('2d'); g.scale(dpr, dpr);
    const css = getComputedStyle(document.documentElement), ink = css.getPropertyValue('--ink'), line = css.getPropertyValue('--line');
    const L = 48, R = 12, T = 14, B = 34, w = W - L - R, hgt = H - T - B;
    const T1 = res.n * res.h;
    g.font = '12px system-ui'; g.fillStyle = ink; g.strokeStyle = line; g.lineWidth = 1;

    // Gumuguhit ng grid lines at labels para sa x-axis at y-axis ng graph
    for (let i = 0; i <= 5; i++) {
        const y = T + hgt * i / 5; g.beginPath(); g.moveTo(L, y); g.lineTo(L + w, y); g.stroke();
        g.textAlign = 'right'; g.fillText((1 - i / 5).toFixed(1), L - 6, y + 4);
        const x = L + w * i / 5; g.textAlign = 'center'; g.fillText((T1 * i / 5).toFixed(0), x, H - 14);
    }

    // Label para sa time axis
    g.textAlign = 'center'; g.fillText('time (days)', L + w / 2, H - 1);

    // Colors at data series para sa S, I, at R lines
    const series = [['S', res.S, '#3b5bdb'], ['I', res.I, '#e03131'], ['R', res.R, '#2f9e44']];
    const step = Math.max(1, Math.floor(res.n / (w * 2)));

    // Ginuguhit yung bawat data series sa canvas
    series.forEach(([name, arr, col], si) => {
        g.strokeStyle = col; g.lineWidth = 2; g.beginPath();
        for (let i = 0; i <= res.n; i += step) {
            const x = L + w * i / res.n, y = T + hgt * (1 - arr[i]);
            i === 0 ? g.moveTo(x, y) : g.lineTo(x, y);
        }
        g.stroke(); g.fillStyle = col; g.textAlign = 'left'; g.fillText(name, L + 8 + si * 28, T + 12);
    });
}

// Pinapatakbo yung selected solver at ipinapakita yung simulation graph at summary
function runSim() {
    const p = params(), tau = +$('tau').value, h = +$('h').value, s = $('solver').value;
    const t0 = performance.now(), res = simulate(p, tau, h, s, true), ms = performance.now() - t0;
    const c = classify(res, p);
    plot(res, p);
    $('sim-stats').innerHTML = `${solverName(s)}, h = ${h}, τ = ${tau}: ${res.n} steps, ${ms.toFixed(2)} ms, ` +
        `amplitude A = ${fmt(c.A, 3)}, class ${badge(c.cls)}` + (res.bad ? ' (halted by divergence guard)' : '');
}


// ---------- Convergence ----------

// Nagpapatakbo ng convergence study para makita kung paano nagbabago yung error sa iba't ibang step sizes
async function runConv() {
    const btn = $('run-conv'), st = $('conv-status'); btn.disabled = true;
    const p = params(), tau = +$('tau').value, hs = [0.5, 0.25, 0.125, 0.0625, 0.03125];
    const ref = await getRef(p, tau, st), rows = [];

    // Tine-test yung Forward Euler at RK4 gamit yung iba't ibang step sizes
    for (const s of ['euler', 'rk4']) {
        let prev = null;
        for (const h of hs) {
            st.textContent = `${solverName(s)}, h = ${h}...`; await tick();
            const res = simulate(p, tau, h, s, false), e = errors(res, ref);
            const order = prev ? Math.log(prev.rmse / e.rmse) / Math.log(2) : NaN;
            const red = prev ? (1 - e.rmse / prev.rmse) * 100 : NaN;
            rows.push([solverName(s), h, fmt(e.rmse), fmt(e.max), fix(order, 3), fix(red, 2), pass(e.rmse < 1e-4)]);
            prev = e;
        }
    }

    // Ipinapakita yung convergence results sa table at tinatapos yung process
    renderTable('conv', ['Solver', 'h (days)', 'RMSE', 'Max abs error', 'Order p', 'RMSE reduction (%)', 'RMSE < 1e-4'], rows);
    st.textContent = 'Done.'; btn.disabled = false;
}


// ---------- Delay Sweep ----------

// Sinusubukan yung iba't ibang delay values para makita kung kailan nagsisimula ang sustained oscillation
async function runSweep() {
    const btn = $('run-sweep'), st = $('sweep-status'); btn.disabled = true;
    const p = params(), a = analytic(p);
    const taus = [2, 4, 5, 6, a.tc, 7, 8, 10, 12, 15].filter(Number.isFinite).sort((x, y) => x - y);
    const combos = []; for (const s of ['euler', 'rk4']) for (const h of [0.5, 0.1, 0.02]) combos.push([s, h]);
    const obs = combos.map(() => null), rows = [];

    // Pinapatakbo yung bawat solver at step size sa lahat ng delay values
    for (const tau of taus) {
        st.textContent = `τ = ${tau.toFixed(3)}...`; await tick();
        const row = [Math.abs(tau - a.tc) < 1e-9 ? `${tau.toFixed(4)} (τc)` : tau];
        combos.forEach(([s, h], ci) => {
            const res = simulate(p, tau, h, s, false), c = classify(res, p);
            if (obs[ci] === null && c.cls === 'sustained') obs[ci] = tau;
            row.push(`${badge(c.cls)} (A=${fmt(c.A, 1)})`);
        });
        rows.push(row);
    }

    // Kinukuha yung observed critical delay at difference nito sa theoretical critical delay
    rows.push(['Observed τ', ...obs.map(o => o === null ? 'none' : fix(o, 4))]);
    rows.push(['Δτ = τobs − τc', ...obs.map(o => o === null || !Number.isFinite(a.tc) ? 'n/a' : fix(o - a.tc, 4))]);
    rows.push(['|Δτ| ≤ 0.70', ...obs.map(o => o === null || !Number.isFinite(a.tc) ? 'n/a' : pass(Math.abs(o - a.tc) <= 0.7))]);

    // Ipinapakita yung delay sweep results at summary sa table
    renderTable('sweep', ['τ (days)', ...combos.map(([s, h]) => `${s === 'rk4' ? 'RK4' : 'Euler'} h=${h}`)], rows);
    st.textContent = Number.isFinite(a.tc) ? `Done. τc = ${fix(a.tc, 4)} days.` : 'Done. No τc available, so Δτ is n/a. Enter a τc override to compare.'; btn.disabled = false;
}


// ---------- Runtime Benchmark and Acceptance ----------

// Sinusukat yung runtime at accuracy ng bawat solver gamit ang iba't ibang step sizes
async function runBench() {
    const btn = $('run-bench'), st = $('bench-status'); btn.disabled = true;
    const p = params(), tau = +$('tau').value, hs = [0.5, 0.25, 0.1, 0.05, 0.01, 0.005], rows = [];
    const ref = await getRef(p, tau, st);

    // Tine-test yung dalawang solvers sa bawat step size
    for (const s of ['euler', 'rk4']) {
        for (const h of hs) {
            st.textContent = `${solverName(s)}, h = ${h}...`; await tick();

            // Tatlong warm-up runs muna bago simulan yung actual timing
            for (let i = 0; i < 3; i++) simulate(p, tau, h, s, false);
            const times = []; let res;

            // Sampung trials para makuha yung average runtime at execution time variations
            for (let i = 0; i < 10; i++) { const t0 = performance.now(); res = simulate(p, tau, h, s, false); times.push(performance.now() - t0); }
            const mean = times.reduce((x, y) => x + y, 0) / 10;
            const sd = Math.sqrt(times.reduce((x, y) => x + (y - mean) ** 2, 0) / 9);
            const e = errors(res, ref), c = classify(res, p);

            // Chine-check kung pasado yung accuracy, stability, at runtime requirements
            const okAcc = e.rmse < 1e-4, okStab = c.cls !== 'unstable' && c.cls === ref.cls, okRun = mean < 50;
            rows.push([solverName(s), h, res.n, mean.toFixed(3), sd.toFixed(3), fmt(e.rmse), badge(c.cls),
                pass(okAcc), pass(okStab), pass(okRun), okAcc && okStab && okRun ? '<span class="ok">ACCEPT</span>' : '<span class="bad">reject</span>']);
        }
    }

    // Ipinapakita yung benchmark results at browser/system information
    renderTable('bench', ['Solver', 'h (days)', 'Steps', 'Mean ms', 'SD ms', 'RMSE', 'Class', 'Accuracy', 'Stability', 'Runtime < 50 ms', 'Overall'], rows);
    $('env').textContent = `Environment: ${navigator.userAgent}; ${navigator.hardwareConcurrency || '?'} logical cores. Reference class at τ = ${tau}: ${ref.cls}.`;
    st.textContent = 'Done.'; btn.disabled = false;
}


// ---------- Event Listeners and Initialization ----------

// Nagse-set ng click events para makapag-switch between simulator tabs
document.querySelectorAll('.tabs button').forEach(b => b.addEventListener('click', () => {
    document.querySelectorAll('.tabs button, .tab').forEach(e => e.classList.remove('active'));
    b.classList.add('active'); $('tab-' + b.dataset.tab).classList.add('active');
    if (b.dataset.tab === 'sim') runSim();
}));

// Nagse-set ng click event para sa lahat ng CSV export buttons
document.querySelectorAll('.export').forEach(b => b.addEventListener('click', () => exportCSV(b.dataset.table)));

// Connects yung run buttons sa kani-kanilang simulation functions
$('run-sim').addEventListener('click', runSim);
$('run-conv').addEventListener('click', runConv);
$('run-sweep').addEventListener('click', runSweep);
$('run-bench').addEventListener('click', runBench);

// Ina-update yung analytical results kapag may binagong input value
document.querySelectorAll('.fields input, .fields select').forEach(i => i.addEventListener('change', () => { showAnalytic(); }));

// Nirere-run yung simulation kapag nagbago yung browser window size para ma-adjust yung graph
window.addEventListener('resize', () => { if ($('tab-sim').classList.contains('active')) runSim(); });

// Initial display ng analytical results at automatic na pag-run ng simulator pag-load ng page
showAnalytic(); runSim();
