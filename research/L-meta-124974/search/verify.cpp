// Exact finite search for OpenGoat unit L-meta-124974.
// Each live wire is its truth table on the 36 one-hot inputs.
// See README.md for the support cases and the projection pruning rule.
#include <algorithm>
#include <array>
#include <cassert>
#include <charconv>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <string>
#include <string_view>
#include <unordered_set>
#include <vector>
using U = uint64_t;
constexpr unsigned cells = 36;
constexpr U domain = (U(1) << cells) - 1, wanted = 19975908733ULL;
int count(U s) { return __builtin_popcountll(s); }
int bit(U s) { return __builtin_ctzll(s); }
struct Family {
  std::array<U, 16> a{};
  unsigned n = 0;
  void put(U x) { a[n++] = x; }
  bool has(U x) const {
    return std::find(a.begin(), a.begin() + n, x) != a.begin() + n;
  }
  void sort() { std::sort(a.begin(), a.begin() + n); }
};
struct Context {
  U goal = wanted;
  Family raw;
  std::vector<std::pair<U, int>> sub;

  uint64_t calls = 0, split = 0, cached = 0;

  std::unordered_set<std::string> no;
};
struct Caps {
  std::array<int8_t, 7> x{};
};
// For each input observation, calculate all observations whose current wire
// word dominates it. The set is found by intersecting truth-table columns.
bool signs(const Family &f, U target, bool inverter) {
  U forced0 = 0, forced1 = 0;
  for (U low = target; low; low &= low - 1) {
    U pos = low & -low, neg = domain ^ target;
    for (unsigned k = f.n; k-- && neg;)
      if (f.a[k] & pos)
        neg &= f.a[k];
    if (neg) {
      if (!inverter)
        return false;
      forced0 |= pos;
      forced1 |= neg;
    }
  }
  for (U high = forced1; high; high &= high - 1) {
    U neg = high & -high, p = forced0;
    for (unsigned k = f.n; k-- && p;)
      if (f.a[k] & neg)
        p &= f.a[k];
    if (p)
      return false;
  }
  return true;
}
std::string signature(const Family &f, bool inv, unsigned reuse,
                      const Caps &caps, size_t m) {
  std::string x(reinterpret_cast<const char *>(f.a.data()), 8 * f.n);
  x.push_back(inv);
  x.push_back(char(reuse));
  x.append(reinterpret_cast<const char *>(caps.x.data()), m);
  return x;
}
bool advance(const Family &f, U value, Caps &caps, const Context &ctx) {
  for (unsigned j = 0; j < ctx.sub.size(); j++) {
    U m = ctx.sub[j].first, v = m & value;
    bool alias = v == 0 || v == m;
    for (unsigned i = 0; !alias && i < ctx.raw.n; i++)
      alias = (ctx.raw.a[i] & m) == v;
    for (unsigned i = 0; !alias && i < f.n; i++)
      alias = (f.a[i] & m) == v;
    if (alias && --caps.x[j] < 0)
      return false;
  }
  return true;
}
bool decide(const Family &f, bool inv, unsigned reuse, const Caps &caps,
            Context &ctx) {
  ++ctx.calls;
  if (f.has(ctx.goal))
    return true;
  if (!signs(f, ctx.goal, inv))
    return false;
  unsigned moves = f.n - 1 + unsigned(inv) + reuse;
  if (!moves)
    return false;
  auto key = signature(f, inv, reuse, caps, ctx.sub.size());
  if (ctx.no.count(key)) {
    ctx.cached++;
    return false;
  }
  ctx.split++;
  auto move = [&](unsigned i, unsigned j, U z, bool unary) {
    if (z == ctx.goal)
      return true;
    if (moves <= 1 || !z || z == domain || ctx.raw.has(z) || f.has(z))
      return false;
    Caps nextcaps = caps;
    if (!advance(f, z, nextcaps, ctx))
      return false;
    for (unsigned kept = 0; kept < (unary ? 2u : 4u); kept++) {
      unsigned copies = count(kept);
      if (copies > reuse)
        continue;
      Family next;
      for (unsigned k = 0; k < f.n; k++) {
        if (k == i && !(kept & 1))
          continue;
        if (!unary && k == j && !(kept & 2))
          continue;
        next.put(f.a[k]);
      }
      next.put(z);
      next.sort();
      if (decide(next, inv && !unary, reuse - copies, nextcaps, ctx))
        return true;
    }
    return false;
  };
  if (inv)
    for (unsigned i = 0; i < f.n; i++) {
      if (move(i, i, domain ^ f.a[i], true))
        return true;
    }
  for (unsigned i = 0; i < f.n; i++)
    for (unsigned j = 0; j < i; j++) {
      if (move(i, j, f.a[i] & f.a[j], false))
        return true;
      if (move(i, j, f.a[i] | f.a[j], false))
        return true;
    }
  if (ctx.no.size() > 500000)
    ctx.no.clear();
  ctx.no.insert(std::move(key));
  return false;
}
Family take(const Family &raw, unsigned chosen) {
  Family f;
  for (unsigned i = 0; i < raw.n; i++)
    if (chosen >> i & 1u)
      f.put(raw.a[i]);
  f.sort();
  return f;
}
bool covers(const Family &f, U target) {
  for (U p = target; p; p &= p - 1) {
    U x = p & -p, match = domain ^ target;
    for (unsigned k = 0; k < f.n; k++)
      match &= f.a[k] & x ? f.a[k] : (domain ^ f.a[k]);
    if (match)
      return false;
  }
  return true;
}
std::vector<U> reference(const std::vector<U> &init, int budget) {
  // No canonicalization, support pruning, monotonicity checks, or lower-bound
  // cuts.
  std::unordered_set<U> result(init.begin(), init.end());
  result.insert(0);
  result.insert(domain);
  std::vector<U> w = init;
  auto dfs = [&](auto &&self, int k, bool canInvert) -> void {
    if (!k)
      return;
    size_t n = w.size();
    for (size_t i = 0; i < n; i++)
      for (size_t j = 0; j <= i; j++)
        for (int op = 0; op < (canInvert ? 3 : 2); op++) {
          if (op == 2 && i != j)
            continue;
          U z = op == 0 ? w[i] & w[j] : op == 1 ? w[i] | w[j] : domain ^ w[i];
          result.insert(z);
          w.push_back(z);
          self(self, k - 1, canInvert && op != 2);
          w.pop_back();
        }
  };
  dfs(dfs, budget, true);
  return {result.begin(), result.end()};
}
bool small(Context &c, unsigned depth) {
  if (c.goal == 0 || c.goal == domain)
    return true;
  for (unsigned s = 1; s < (1u << c.raw.n); s++) {
    auto f = take(c.raw, s);
    if (!covers(f, c.goal))
      continue;
    for (int t = 0; t <= 1; t++)
      if (depth + 1 >= f.n + t) {
        Caps cp;
        if (decide(f, t, depth + 1 - f.n - t, cp, c))
          return true;
      }
  }
  return false;
}
int main(int argc, char **argv) {
  if (argc != 2) {
    std::fprintf(
        stderr, "Usage: verify self-test | verify CASE_INDEX (0 through 48)\n");
    return 2;
  }
  Context c;
  for (int i = 0; i < 12; i++) {
    U mask = 0;
    for (int r = 0; r < 6; r++)
      for (int j = 0; j < 6; j++)
        if (i == r || i == 6 + j)
          mask |= U(1) << (6 * r + j);
    c.raw.put(mask);
  }
  if (std::string(argv[1]) == "self-test") {
    c.raw.n = 0;
    for (unsigned i = 0; i < 4; i++) {
      U x = 0;
      for (unsigned j = 0; j < cells; j++)
        if ((j >> i) & 1)
          x |= U(1) << j;
      c.raw.put(x);
    }
    std::vector<U> group(c.raw.a.begin(), c.raw.a.begin() + 4);
    int tested = 0;
    for (int d = 1; d <= 4; d++) {
      auto got = reference(group, d);
      std::unordered_set<U> valid(got.begin(), got.end());
      for (unsigned i = 0; i < 65536; i += 37) {
        U x = 0;
        for (unsigned j = 0; j < cells; j++)
          if ((i >> (j % 16)) & 1)
            x |= U(1) << j;
        c.goal = x;
        c.no.clear();
        if (small(c, d) != bool(valid.count(x))) {
          std::printf("mismatch %u %d\n", i, d);
          return 3;
        }
        tested++;
      }
      for (U x : got) {
        c.goal = x;
        c.no.clear();
        if (!small(c, d)) {
          std::puts("lost known circuit");
          return 4;
        }
        tested++;
      }
    }
    std::printf("%d reference comparisons passed\n", tested);
    return 0;
  }
  int index = -1;
  std::string_view arg(argv[1]);
  auto parse = std::from_chars(arg.data(), arg.data() + arg.size(), index);
  if (parse.ec != std::errc{} || parse.ptr != arg.data() + arg.size() ||
      index < 0 || index >= 49) {
    std::fputs("CASE_INDEX must be an integer from 0 through 48.\n", stderr);
    return 2;
  }
  // These unrestricted lower bounds are proved in the two upstream
  // subtable files cited in the accompanying verification note.
  c.sub.push_back({domain & ~(c.raw.a[2] | c.raw.a[6]), 12});
  c.sub.push_back({domain & ~(c.raw.a[1] | c.raw.a[8]), 11});
  std::vector<unsigned> supports;
  for (unsigned s = 1; s < 4096; s++)
    if (covers(take(c.raw, s), wanted))
      supports.push_back(s);
  if (supports.size() != 49) {
    std::fputs("Unexpected support count.\n", stderr);
    return 5;
  }
  auto f = take(c.raw, supports[index]);
  for (int t = 0; t <= 1; t++) {
    Caps cp;
    for (unsigned i = 0; i < c.sub.size(); i++)
      cp.x[i] = 13 - c.sub[i].second;
    c.no.clear();
    if (decide(f, t, 14 - f.n - t, cp, c)) {
      std::printf("reachable %u %d\n", supports[index], t);
      return 10;
    }
  }
  std::printf(
      "case=%d support=%u excluded calls=%llu expanded=%llu cache_hits=%llu\n",
      index, supports[index], (unsigned long long)c.calls,
      (unsigned long long)c.split, (unsigned long long)c.cached);
  return 0;
}
