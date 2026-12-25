// Normal fragment links work without JavaScript. With it, show one argument at
// a time, retaining a stable address for every result and Lean declaration.
const byId = id => document.getElementById(id);
const main = byId("main");
const views = Array.from(main.querySelectorAll(".view"));
const chapters = Array.from(main.querySelectorAll(".chapter"));
const links = Array.from(byId("contents").querySelectorAll('a[href^="#"]'));
const search = byId("reference-search");
const mobile = window.matchMedia("(max-width: 940px)");
const title = document.title;

const agent = navigator.userAgent;
const iPhone = /iPhone|iPod/.test(agent);
// Safari 26 can still identify its system as iOS 18. Use Safari's version.
const safariVersion = Number(agent.match(/Version\/(\d+)/)?.[1]);
for (const link of document.querySelectorAll('a[target="ellipsoid-machinascript"]')) {
  if (iPhone) {
    // Use normal navigation so Back returns to the blueprint after each tap.
    link.removeAttribute("target");
    link.title = "Open the machinascript";
    if (safariVersion < 26) {
      // WKPDFView understands #page40 but neither #page=40 nor #nameddest.
      link.hash = "page" + (link.dataset.page || link.hash.slice("#page=".length));
    }
  } else if (agent.includes("Chrome/")) {
    // Chromium can ignore fragment changes in a reused PDF tab.
    link.search = link.hash.slice(1);
  }
}

const searchRows = new Map();
for (const section of chapters) {
  for (const part of section.querySelectorAll(".part")) {
    const heading = section.querySelector("h2").textContent + " " + (part.querySelector("h3")?.textContent ?? "");
    for (const item of part.querySelectorAll("li")) {
      const result = Array.from(item.querySelectorAll(".result span"), s => s.textContent).join(" ");
      searchRows.set(item, (heading + " " + result + " " + item.dataset.terms).toLowerCase());
    }
  }
}
const menu = byId("menu");

const diagram = document.querySelector(".statement-dag");
const chart = diagram.querySelector(".organogram");
const chartHint = diagram.querySelector(".hint");
const touch = window.matchMedia("(pointer: coarse)");
// A phone shows numbers only. There the first tap names a result and traces
// its links, so a stray tap while scrolling never leaves the page.
const compact = window.matchMedia(
  "(max-width: 599px), (max-width: 940px) and (max-height: 499px)");
const noHover = window.matchMedia("(hover: none)");
const tapFirst = () => compact.matches && noHover.matches;
const hoverHint = chartHint.textContent;
const instructions = () => tapFirst()
  ? "Tap a number to see its name and links. Tap it again to open it."
  : touch.matches ? "Follow the lines down to prerequisites. Tap a result to open it." : hoverHint;
let selected = null;
let traced;
const statements = new Map(Array.from(chart.querySelectorAll("a"), a => [a.hash.slice(1), a]));
const connectors = chart.querySelectorAll("path");
const flow = chart.querySelector(".flow");

diagram.addEventListener("toggle", () => {
  if (!diagram.getClientRects().length) return;
  if (diagram.open) diagram.scrollIntoView({block: "start"});
  else window.scrollTo(0, 0);
});

function trace(link) {
  // Tapping "Open" blurs the selected box first. Keep that link in place.
  if (link === traced) return;
  traced = link;
  const key = link?.hash.slice(1);
  chartHint.textContent = link?.getAttribute("aria-label") || instructions();
  if (link && tapFirst()) {
    chartHint.textContent = chartHint.textContent.replace("Proposition", "Prop.");
    const open = document.createElement("a");
    open.href = link.hash;
    open.textContent = "Open →";
    chartHint.append(" ", open);
  }
  chart.classList.toggle("tracing", Boolean(link));
  const neighbors = new Set();
  const stripes = [];
  for (const path of connectors) {
    const {from, to} = path.dataset;
    const connected = key === from || key === to;
    path.classList.toggle("connected", connected);
    if (!connected) continue;
    neighbors.add(key === from ? to : from);
    // Start every pattern at the selected statement to align shared stems.
    // Reverse the motion on lines leading up to results that use it.
    const points = path.getAttribute("d").slice(1).split(" ");
    if (key === to) points.reverse();
    const stripe = document.createElementNS(flow.namespaceURI, "polyline");
    stripe.setAttribute("points", points.join(" "));
    stripe.classList.toggle("outgoing", key === to);
    stripes.push(stripe, stripe.cloneNode());
  }
  flow.replaceChildren(...stripes);
  for (const [id, node] of statements) {
    node.classList.toggle("current", node === link);
    node.classList.toggle("neighbor", neighbors.has(id));
  }
}

for (const link of statements.values()) {
  // Touch browsers imitate these before a click. Leave the tap to the click.
  link.addEventListener("mouseenter", () => { if (!tapFirst()) trace(link); });
  link.addEventListener("mouseleave", () => { if (!tapFirst()) trace(chart.querySelector("a:focus-visible")); });
  link.addEventListener("focus", () => trace(link));
  link.addEventListener("blur", () => trace(selected));
}

function select(link) {
  selected = link;
  trace(link);
}

chart.addEventListener("click", event => {
  // Keyboard activation has no click count and opens the result directly.
  if (!tapFirst() || event.detail === 0) return;
  const link = event.target.closest("a");
  if (link && link === selected) return;
  event.preventDefault();
  event.stopPropagation();
  select(link);
});
for (const query of [compact, noHover]) query.addEventListener("change", () => {
  traced = undefined;
  select(null);
});
trace(null);

function toggleMenu(open) {
  menu.hidden = !mobile.matches;
  byId("contents").hidden = mobile.matches && !open;
  menu.setAttribute("aria-expanded", String(open));
}

function filterIndex() {
  // WebKit can reset the field on Back while retaining the filtered list.
  if (iPhone) search.defaultValue = search.value;
  const terms = search.value.trim().toLowerCase().split(/\s+/).filter(Boolean);
  let count = 0;
  for (const section of chapters) {
    let sectionCount = 0;
    for (const part of section.querySelectorAll(".part")) {
      let found = false;
      for (const item of part.querySelectorAll("li")) {
        const text = searchRows.get(item);
        item.hidden = !terms.every(word => /^(?:\d+|[a-z])\.\d+$/.test(word)
          ? item.querySelector(".ref").textContent.toLowerCase().endsWith(" " + word)
          : text.includes(word));
        if (!item.hidden) {
          found = true;
          sectionCount++;
        }
      }
      part.hidden = terms.length > 0 && !found;
    }
    section.hidden = terms.length > 0 && !sectionCount;
    count += sectionCount;
  }
  byId("matches").textContent = terms.length ? (count ? count + (count === 1 ? " result" : " results") :
    "No matching statement. Try another number or a shorter phrase.") : "";
}

function navigate() {
  // Older links to Proposition 1.2 used the label of the former overview.
  if (location.hash === "#prop:inputs") history.replaceState(null, "", "#prop:surplus-clt");
  const target = byId(location.hash.slice(1));
  const part = target?.classList.contains("part");
  const chapter = target?.closest(".chapter");
  const view = chapter ? byId("manuscript") :
    target?.classList.contains("view") ? target : byId("dependencies");
  const current = chapter ? chapter.id : view.dataset.section ||
    (view.classList.contains("lean") ? "sources" : view.id);
  for (const item of views) item.hidden = item !== view;
  for (const link of links) {
    if (link.hash === "#" + current) link.setAttribute("aria-current", "location");
    else link.removeAttribute("aria-current");
  }
  if (view.id === "manuscript") {
    byId("find").hidden = Boolean(chapter);
    if (chapter) {
      for (const section of chapters) section.hidden = section !== chapter;
      for (const item of chapter.querySelectorAll(".part,li")) item.hidden = false;
    } else {
      filterIndex();
    }
  }
  toggleMenu(false);
  const heading = chapter ? chapter.querySelector("h2") : view.querySelector("h1");
  document.title = view.id === "dependencies" ? title : heading.textContent + " · Ellipsoid fitting";
  if (part) {
    target.scrollIntoView();
    target.focus({preventScroll: true});
    return;
  }
  // Back restores the whole organogram and the selected statement.
  const origin = statements.get(history.state?.statement);
  if (origin?.getClientRects().length) {
    diagram.scrollIntoView({block: "start"});
    origin.scrollIntoView({block: "nearest"});
    origin.focus({preventScroll: true});
    return;
  }
  window.scrollTo(0, 0);
  if (view.id === "manuscript" && !chapter && !touch.matches) search.focus({preventScroll: true});
  else main.focus({preventScroll: true});
}

menu.addEventListener("click", () => toggleMenu(byId("contents").hidden));
mobile.addEventListener("change", () => {
  toggleMenu(false);
  // When rotation moves the contents to the top, keep the graph controls visible.
  if (diagram.open && diagram.getClientRects().length) {
    const header = diagram.querySelector(".dag-header").getBoundingClientRect();
    if (header.bottom > 0 && header.top < header.height) diagram.scrollIntoView({block: "start"});
  }
});
search.parentElement.hidden = false;
byId("contents").querySelector("kbd").hidden = false;
search.addEventListener("input", filterIndex);
document.addEventListener("keydown", event => {
  if (event.key === "Escape") {
    if (document.activeElement === search) {
      search.value = "";
      filterIndex();
    } else if (diagram.open && diagram.contains(document.activeElement)) {
      diagram.open = false;
      diagram.querySelector("summary").focus({preventScroll: true});
    } else if (mobile.matches && !byId("contents").hidden) {
      toggleMenu(false);
      menu.focus();
    }
  }
  if (event.key !== "/" || event.altKey || event.ctrlKey || event.metaKey ||
      document.activeElement === search) return;
  event.preventDefault();
  if (location.hash !== "#manuscript") location.hash = "manuscript";
  else search.focus();
});
document.addEventListener("click", event => {
  const link = event.target.closest('a[href^="#"]');
  if (link && diagram.contains(link)) history.replaceState({statement: link.hash.slice(1)}, "");
  if (link && link.hash === location.hash && link.hash !== "#main") {
    event.preventDefault();
    navigate();
  }
  if (link?.hash === "#main") {
    event.preventDefault();
    main.focus();
  }
});
window.addEventListener("hashchange", navigate);
navigate();
