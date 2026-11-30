// Exact le_int, ge_int, le_star of explore.py in C++, for positions of at most 64 cells.
// Build: g++ -O2 -shared -fPIC -o cgtcore.so cgtcore.cpp   (explore.py loads it when present).
// A position is a string over "TF."; toads (Left) move right, frogs (Right) move left.
#include <cstdint>
#include <cstring>
#include <unordered_map>
#include <vector>
#include <cstdlib>
typedef uint64_t u64;
struct Pos { u64 t, f; int L; };
struct Key { u64 t, f; int32_t L, q; bool operator==(const Key &o) const { return t == o.t && f == o.f && L == o.L && q == o.q; } };
struct KH { size_t operator()(const Key &k) const {
  u64 x = k.t * 0x9E3779B97F4A7C15ULL ^ (k.f + 0x632BE59BD9B4E019ULL + (x_rot(k.t))) ^ ((u64)(uint32_t)k.L << 40) ^ (u64)(uint32_t)k.q;
  x ^= x >> 33; x *= 0xff51afd7ed558ccdULL; x ^= x >> 33; x *= 0xc4ceb9fe1a85ec53ULL; x ^= x >> 33; return x; }
  static u64 x_rot(u64 v) { return (v << 23) | (v >> 41); } };
static std::unordered_map<Key, bool, KH> memo;
static inline u64 bit(int i) { return 1ULL << i; }
static void lmoves(const Pos &p, std::vector<Pos> &o) {
  u64 occ = p.t | p.f;
  for (int i = 0; i < p.L; i++) if (p.t & bit(i)) {
    if (i + 1 < p.L && !(occ & bit(i + 1))) o.push_back({p.t ^ bit(i) ^ bit(i + 1), p.f, p.L});
    else if (i + 2 < p.L && (p.f & bit(i + 1)) && !(occ & bit(i + 2))) o.push_back({p.t ^ bit(i) ^ bit(i + 2), p.f, p.L});
  }
}
static void rmoves(const Pos &p, std::vector<Pos> &o) {
  u64 occ = p.t | p.f;
  for (int i = 0; i < p.L; i++) if (p.f & bit(i)) {
    if (i >= 1 && !(occ & bit(i - 1))) o.push_back({p.t, p.f ^ bit(i) ^ bit(i - 1), p.L});
    else if (i >= 2 && (p.t & bit(i - 1)) && !(occ & bit(i - 2))) o.push_back({p.t, p.f ^ bit(i) ^ bit(i - 2), p.L});
  }
}
// query codes: kind*1024 + (n + 512); kind 0 le_int, 1 ge_int, 2 le_star
static bool le_int(const Pos &p, int n); static bool ge_int(const Pos &p, int n);
static bool lookup(const Pos &p, int kind, int n, bool &v) {
  auto it = memo.find(Key{p.t, p.f, p.L, kind * 1024 + n + 512}); if (it == memo.end()) return false; v = it->second; return true; }
static bool store(const Pos &p, int kind, int n, bool v) { memo[Key{p.t, p.f, p.L, kind * 1024 + n + 512}] = v; return v; }
static bool le_int(const Pos &p, int n) {
  bool v; if (lookup(p, 0, n, v)) return v;
  std::vector<Pos> ls; lmoves(p, ls);
  for (auto &q : ls) {
    if (n >= 1 && le_int(q, n - 1)) continue;
    std::vector<Pos> rs; rmoves(q, rs); bool ok = false;
    for (auto &r : rs) if (le_int(r, n)) { ok = true; break; }
    if (!ok) return store(p, 0, n, false);
  }
  if (n < 0) { std::vector<Pos> rs; rmoves(p, rs); for (auto &r : rs) if (le_int(r, n + 1)) return store(p, 0, n, true); return store(p, 0, n, false); }
  return store(p, 0, n, true);
}
static bool ge_int(const Pos &p, int n) {
  bool v; if (lookup(p, 1, n, v)) return v;
  std::vector<Pos> rs; rmoves(p, rs);
  for (auto &q : rs) {
    if (n <= -1 && ge_int(q, n + 1)) continue;
    std::vector<Pos> ls; lmoves(q, ls); bool ok = false;
    for (auto &r : ls) if (ge_int(r, n)) { ok = true; break; }
    if (!ok) return store(p, 1, n, false);
  }
  if (n > 0) { std::vector<Pos> ls; lmoves(p, ls); for (auto &r : ls) if (ge_int(r, n - 1)) return store(p, 1, n, true); return store(p, 1, n, false); }
  return store(p, 1, n, true);
}
static bool le_star(const Pos &p, int n) {
  bool v; if (lookup(p, 2, n, v)) return v;
  if (ge_int(p, n)) return store(p, 2, n, false);
  std::vector<Pos> ls; lmoves(p, ls);
  for (auto &q : ls) {
    if (le_int(q, n)) continue;
    std::vector<Pos> rs; rmoves(q, rs); bool ok = false;
    for (auto &r : rs) if (le_star(r, n)) { ok = true; break; }
    if (!ok) return store(p, 2, n, false);
  }
  return store(p, 2, n, true);
}
static Pos parse(const char *s) { Pos p{0, 0, (int)strlen(s)}; if (p.L > 64) abort(); for (int i = 0; i < p.L; i++) { if (s[i] == 'T') p.t |= bit(i); else if (s[i] == 'F') p.f |= bit(i); } return p; }
extern "C" {
int c_le_int(const char *s, int n) { return le_int(parse(s), n); }
int c_ge_int(const char *s, int n) { return ge_int(parse(s), n); }
int c_le_star(const char *s, int n) { return le_star(parse(s), n); }
long c_memo_size() { return (long)memo.size(); }
}
