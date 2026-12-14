const navLinks = Array.from(document.querySelectorAll("aside nav a"));
if ("IntersectionObserver" in window) {
  const observer = new IntersectionObserver(entries => {
    for (const entry of entries) {
      if (!entry.isIntersecting) continue;
      for (const link of navLinks) {
        if (link.hash === "#" + entry.target.id) link.setAttribute("aria-current", "location");
        else link.removeAttribute("aria-current");
      }
    }
  }, {rootMargin: "0px 0px -70% 0px"});
  document.querySelectorAll(".chapter").forEach(section => observer.observe(section));
}

const search = document.getElementById("reference-search");
if (search) {
  search.parentElement.hidden = false;
  const sections = Array.from(document.querySelectorAll("#manuscript details"));
  let previouslyOpen;
  const filter = () => {
    const term = search.value.trim().toLowerCase();
    if (term && !previouslyOpen) previouslyOpen = sections.filter(section => section.open);
    let found = false;
    for (const section of sections) {
      let visible = false;
      for (const row of section.querySelectorAll("li")) {
        row.hidden = !row.querySelector("a").textContent.toLowerCase().includes(term);
        visible ||= !row.hidden;
      }
      section.hidden = !visible;
      if (term) section.open = visible;
      else if (previouslyOpen) section.open = previouslyOpen.includes(section);
      found ||= visible;
    }
    if (!term) previouslyOpen = null;
    document.getElementById("reference-empty").hidden = found;
  };
  search.addEventListener("input", filter);
  filter();
}

const packed = document.getElementById("graph-data");
const fullMap = document.querySelector(".full-map");
if (fullMap) {
  const view = fullMap.parentElement;
  const {width, height} = fullMap.viewBox.baseVal;
  let scale = 1;
  document.querySelector(".map-zoom").hidden = false;
  for (const button of document.querySelectorAll("[data-zoom]")) {
    button.addEventListener("click", () => {
      const mode = button.dataset.zoom;
      scale = mode === "fit" ? Math.min(1, view.clientWidth / width) :
              mode === "reset" ? 1 : Math.min(2, Math.max(.15, scale * (mode === "in" ? 1.25 : .8)));
      fullMap.setAttribute("width", width * scale);
      fullMap.setAttribute("height", height * scale);
    });
  }
  const boxes = Array.from(fullMap.querySelectorAll(".map-node"));
  const edges = Array.from(fullMap.querySelectorAll(".edge"));
  function highlight(id) {
    fullMap.classList.toggle("has-focus", Boolean(id));
    const adjacent = new Set([id]);
    for (const edge of edges) {
      const on = id && (edge.dataset.from === id || edge.dataset.to === id);
      edge.classList.toggle("related", Boolean(on));
      if (on) {
        adjacent.add(edge.dataset.from);
        adjacent.add(edge.dataset.to);
      }
    }
    for (const box of boxes) box.classList.toggle("related", adjacent.has(box.dataset.node));
  }
  for (const box of boxes) {
    box.addEventListener("mouseenter", () => highlight(box.dataset.node));
    box.addEventListener("mouseleave", () => highlight(null));
    box.addEventListener("focus", () => highlight(box.dataset.node));
    box.addEventListener("blur", () => highlight(null));
    box.addEventListener("click", () => {
      const article = document.getElementById(box.dataset.node);
      article.querySelector("details.formal").open = true;
      article.querySelector("details.formal details:last-of-type").open = true;
    });
  }
}

if (packed) {
  const nodes = JSON.parse(packed.textContent);
  const byName = new Map(nodes.map(n => [n.name, n]));
  const selector = document.getElementById("target");
  const diagram = document.getElementById("neighbours");
  for (const n of nodes) {
    let group = Array.from(selector.children).find(g => g.label === n.chapter);
    if (!group) {
      group = document.createElement("optgroup");
      group.label = n.chapter;
      selector.append(group);
    }
    group.append(new Option(n.ref + " · " + n.title, n.name));
  }
  function renderGraph() {
    const node = byName.get(selector.value);
    if (!node) return;
    diagram.replaceChildren();
    const prerequisites = node.needs.map(name => byName.get(name));
    const users = nodes.filter(other => other.needs.includes(node.name));
    for (const [title, list, selected] of [
      ["Prerequisites →", prerequisites, false],
      ["Selected declaration", [node], true],
      ["→ Used by", users, false]
    ]) {
      const col = document.createElement("div");
      col.className = "column";
      const heading = document.createElement("span");
      heading.textContent = title;
      col.append(heading);
      if (!list.length) {
        const empty = document.createElement("span");
        empty.className = "empty";
        empty.textContent = "None in this selection";
        col.append(empty);
      }
      for (const other of list) {
        const element = document.createElement(selected ? "a" : "button");
        element.textContent = other.ref + " · " + other.title;
        element.title = other.name;
        if (selected) {
          element.href = "#" + other.id;
          element.className = "selected";
        } else {
          element.type = "button";
          element.addEventListener("click", () => {
            selector.value = other.name;
            renderGraph();
            selector.focus();
          });
        }
        col.append(element);
      }
      diagram.append(col);
    }
  }
  const mainName = document.getElementById("top").dataset.theorem;
  selector.value = byName.has(mainName) ? mainName : nodes[0].name;
  selector.addEventListener("change", renderGraph);
  renderGraph();
  document.getElementById("explorer").hidden = false;
}
