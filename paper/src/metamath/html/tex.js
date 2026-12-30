window.MathJax = {
  options: { menuOptions: { settings: {
    enrich: false, speech: false, braille: false, assistiveMml: true } } },
  startup: {
    typeset: false,
    ready: function () {
      MathJax.startup.defaultReady();
      var els = Array.prototype.slice.call(document.querySelectorAll('span.tex'));
      var io = null, next = 0, started = false;
      var idle = window.requestIdleCallback || function (f) { return setTimeout(f, 50); };
      var typeset = function (batch) {
        batch = batch.filter(function (el) { return !el.typeset; });
        batch.forEach(function (el) {
          el.typeset = true;
          if (io) io.unobserve(el);
          el.textContent = '\\(' + el.textContent + '\\)';
        });
        return MathJax.startup.promise = MathJax.startup.promise
          .then(function () { return batch.length && MathJax.typesetPromise(batch); })
          .catch(function (e) { console.error(e); });
      };
      var rest = function () {
        while (next < els.length && els[next].typeset) next++;
        if (next < els.length) typeset(els.slice(next, next + 100)).then(function () { idle(rest); });
      };
      if (!('IntersectionObserver' in window)) { typeset(els); return; }
      io = new IntersectionObserver(function (es) {
        var p = typeset(es.filter(function (e) { return e.isIntersecting; })
                          .map(function (e) { return e.target; }));
        if (!started) { started = true; p.then(function () { idle(rest); }); }
      }, { rootMargin: '1500px 0px' });
      els.forEach(function (el) { io.observe(el); });
    }
  }
};
