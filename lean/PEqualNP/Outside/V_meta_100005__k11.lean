import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100005__k11_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

-- Backward extraction: NatReach d roots p bank + Avail d bank T -> RunD d (T &&& d) s ws!
theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

-- Essential variable lemma + lower_slice + lower_base + lower_iso!
theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

-- moveBits & lower_iso!
def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

-- lower_slice!
def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

-- poolCut (compact 52-bit hint!) + covers + eval6 + bar!
def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

-- covers, eval6, hw256, hk, bsr, bar, bar_all!
def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

-- Fast bitmask-decorated covers (150x faster than per-pair testBit!)
def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

-- Bridge: HasCircuitSize 8 fG s -> Lower mask256 xs256 (enc256 fG) lb -> lb <= s!
def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    -- Use gvN_step directly on roots=roots:
    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xeee0eac0a0a00000cc00000000000000eee0eac0a0a00000cc00000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_127
def pairsG : List (Nat × Nat) := [(21, 85), (23, 87), (26, 58), (27, 59), (29, 93), (30, 62), (31, 63), (31, 95), (38, 102), (39, 103), (41, 105), (42, 58), (43, 59), (43, 107), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (50, 58), (51, 59), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 58), (57, 59), (57, 121), (60, 62), (61, 63), (61, 125), (69, 85), (70, 102), (71, 87), (71, 103), (73, 105), (75, 107), (77, 93), (77, 109), (78, 110), (79, 95), (79, 111), (81, 85), (83, 87), (84, 85), (86, 87), (86, 118), (89, 93), (89, 121), (90, 122), (91, 95), (91, 123), (92, 93), (94, 95), (94, 126), (97, 105), (98, 102), (99, 103), (99, 107), (100, 102), (101, 103), (101, 109), (101, 117), (104, 105), (106, 107), (106, 110), (106, 122), (108, 109), (108, 110), (113, 117), (113, 121), (114, 118), (114, 122), (115, 119), (115, 123), (116, 117), (116, 118), (120, 121), (120, 122), (124, 125), (124, 126)]
def r1sG : List Nat := [21, 23, 26, 27, 29, 30, 31, 31, 38, 39, 41, 42, 43, 43, 45, 46, 46, 47, 47, 50, 51, 53, 54, 54, 55, 55, 56, 57, 57, 60, 61, 61, 69, 70, 71, 71, 73, 75, 77, 77, 78, 79, 79, 81, 83, 84, 86, 86, 89, 89, 90, 91, 91, 92, 94, 94, 97, 98, 99, 99, 100, 101, 101, 101, 104, 106, 106, 106, 108, 108, 113, 113, 114, 114, 115, 115, 116, 116, 120, 120, 124, 124]
def r2sG : List Nat := [85, 87, 58, 59, 93, 62, 63, 95, 102, 103, 105, 58, 59, 107, 109, 62, 110, 63, 111, 58, 59, 117, 62, 118, 63, 119, 58, 59, 121, 62, 63, 125, 85, 102, 87, 103, 105, 107, 93, 109, 110, 95, 111, 85, 87, 85, 87, 118, 93, 121, 122, 95, 123, 93, 95, 126, 105, 102, 103, 107, 102, 103, 109, 117, 105, 107, 110, 122, 109, 110, 117, 121, 118, 122, 119, 123, 117, 118, 121, 122, 125, 126]
def mpG : Nat := 0x3ffffffffffffffffffff
def pool6G : List Nat := [103746720327253, 67308133901882, 51811522145082, 86995357809237, 126784671922790, 126646628989545, 50841229088058, 136680326904425, 60676704392506, 136542335613542, 95053706848597, 47671174585658, 100396645628501, 116936111707450, 50982593325370, 47396296217914, 47413476283706]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 10
  | 6 => 207
  | 7 => 710
  | 8 => 417
  | 9 => 24
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xcf2cc60a7d58faa5766ed47974e7fbe064598d74381bdeeb2b6b34470c270cd9049bdc5601ac64c0
  | 6, 0 => 0x1910f02718415b0417f6bf5a177d3f6b16db661a16928db315cf6dc5158f8b87155923161527dde91526ca511522bb4614e6531a14820ea514566e1b13cf386b138e6250136cde4c133958aa13346b2111cc76e711bdec38114bb9bb11142abb10d541bb1063eb920f16fb550ec867210e7b485b0e2072300de591430cf95e9b0b3571a80a3cfd460a2f024c09d210e409a901a909842ec308f0e77008edc28e0863b3ff07b9224e0799517a076a4b360653eb08053e0d32050e48ce0453b61d0419fa1103eb20ac03b6573c039e2798036978fc035754630255d40a02146de901e21a6a01c6b55201b1e65201735e18015eddd10049635f003fdc5800176d44
  | 6, 1 => 0x3b6307fc3a3ea4f539f0f151386e5ce638298ff5375783c73701c371367246f134875c15341fce7933a787233310a8c532eb653831ba953b30f847f430d6b87e303634ab2f20f1e62dde83642db4c5652db2f07e2d7402e62d332ccb2cf03f8a2c9fd0ad2c6866752bb6675a2a19d8dd2a0ba35229975ccb2913112a28f719bf28e9d99128ad15642896cf27275e69d926e6235a25fc87d7253df1f12533e1c924d2b392249fff3d240d5cb423a95c5823200de621ffb3651f8dc9211f8bd9191f8088f31ef0f7e01ea0af631e83b1051e113fa51e0694441d17d85e1c8c94f51c8bfb3f1c4675751c1ed71c1b1b87f51ae99eef1a6e07ac1a2929ac1a1dfa6b
  | 6, 2 => 0x9de3e15b9233e7de8d05e19e7c1e34a679c7717e789afcba7763a8e075a5196c756cf2637562df8a715454587009635a6e2fc3f56cf3180a6cc00af26add6de269d5b5366807925565dbb605635dd4a2631763b55fd357a15f93c5ed5e4f72a25c3e76815ac4b2d55960bc74594311d4591270ca5625b56355bee39954f71f7f53f487a252ef399a51b3875c513d5355510291cf50fee15150a7e5704f727bc54f4bdbdb4ec0c3434e3dff634de5611e4d9787324d5564cc4c1015f64beb65cc4a3f80504a219f004a19fc0a470c69ff46c5f2974632a3d14525ca7a43781d0c429129474227c3f241e9ba9a3ff852123fda365d3e322ccb3dfb426a3cc95333
  | 6, 3 => 0xe6d57e53df4548b4cf2cc60ac139ab93bf446e33ba1a5619b779da97b37d4853b2b15729b2a1c493b2462eacb024cba7acb27933a7f6a02ca5c85307
  | 7, 0 => 0x700f42e06eb86ba06ea8bbd06e6a5af06e007f306cb4f9006702c4b0630f1ee060a6a3f06088b0005f27b2705adbcb6059949cc058b0cfc05754716054b7f56053fd139052a474c052962420508f76c04e3e22c04c274a2048b09aa0484cc9b045ad59204597f0c042f063b0419fa110409a9b203b66013039d8bc8039ca40c037b898703652a72032fbc3403214ee002dd727602d6b59702c3a51a02af43b60285c8da027a56cc027125bd026b0ef802672d6002608f5601e097d801d9bbc601c0a2e7019b0ddb014b17eb0145ee0801405004012a99ce00e3454100ddacaa00bd3370008cadbf006a4c53006590fa003debbf002bd6910026efe00013caee
  | 7, 1 => 0xe34febe0e18e35e0e150fb00e0758090de89fb60d90b8880d69f8b30d16ba5e0d0c48db0cde70a10cd582ae0c7135af0c6a32600c6102920c51f0e90c18ba750c0a8b450bfd43840bda75390b9faaee0b9a2f320b802fe30b37ca880b20270b0b1c73410ae8361f0ac65b250a91bd830a8c95a10a8910280a6e173a0a6cb8d80a5779500a4627ff0a43a2c80a35e04f0a2b19e90a15f3e709d2cdcf09c7034909c3526309a901a90998f671098f4acd097f32020979dcf50978792d09717e6809380fd4091783d6090bc326090035de08ff05a508c240fe089a90f10891d3ec080ed2800800c97f07c4f17b07b3f6a507778738076ca8b507689f95072f7f9a
  | 7, 2 => 0x17bf34b4175808f01720c066170de0651706d02816db87d516c52c0a16ac241d168c80331677a176166030cc165ad6cc1656649f165248d9161db57d15e1007b15c9631715c3c94b159bd474155cd5bf152e337514e9bf2214cb53df14a27132148bcc9213f7d32513db80c413cf6c7313b644a2137d159a13525e14130cb9c812c994d312a1df22127d75521269369b12373fbc12344f22122f385d12244500121ffd3e120d0f3e11ed677b11aeb74a11a581a2119b4df51192bda41167acd0114521371100ace410ffcc9c10c2f50510b85765109d10ee105286ac102d253b1028bc6b101d8e9e1019c3b40f3ad1d20e9463140e7c53330e46261f0e41ea2f
  | 7, 3 => 0x1f5c86281f3b29621ed7b4ba1ed15e401ec922211ebb6f221e4bb9171e320d4e1e2997161e0bcd4b1e084ac21df416091df2033f1dd37b561dcbd4a91d9e8e0a1d89e1ee1d3c2d0e1cfe6a971cf51ab41ceb37d71cbc460c1caf01861cadccc41c748d341c71e4881c463f541c39af881c1b4f211c0f84c21be8b7041bb5f8361b02b2151afc0e421ae84c021abab8251aa030a61a8af6b41a7a907b1a4084d81a1dfa6b19f6988819edad7f19cc335119bdb68d19a37236195e111b193520121931313f1919e2161910df2a190d62d6190c087619011df918c6294d18c30b6f18a974001883f6f618780cfb1874ded01815c0da18043d5a17e67a6017c4581e
  | 7, 4 => 0x27b71d74279ef905278b7ca5274327e326eb0ba526e6235a26cf67d326aad175268b581726668a43265d7657262a02d82616ccf42605cd0d25fbf88525ddddd225c8bcd825c807b925b8ea7e259602d12592bbe825615580254d36b024dfa62b24a7126b24a340dd248f15d7246cacb8244f18fe240d5cb423eeb04a23dab2aa23daaaca23daa7b423d66c0123ae3ad0237cdf75235ca74e233bb58923283cb822d4f880227eed50227ead7922776461225eb2ef221cbacf21c8a7c121af3d4421811b9d2174f911213bcf58211c5a1e20cd6dc520a9d5a32095c482208cfc25208cecac206a95232064ef8c2022bf7d2003596b1ff036351fc528921f9ae7d9
  | 7, 5 => 0x31cb1f3231980a4b3104722e30f8a76830e893b330cc821c30c1874830be633530a3dd94307563bc305d900f3056d59930166e86300855542fce003c2f9746aa2f4f3ae72f3605002f2ce4cc2f0fa6db2ec3067e2e93880f2e51cea52e30869a2e2d98992df7d7e62dcef4e22dcabd7e2dc2dfc42d920e5c2cf5ce802cd3970b2ccc85b82cc663a72c6d3d172c46766c2bdcebf62bc41b672ba14e5f2b4fb9e82b30777a2ae9ebb22ae907422adb17f52aafe87f2a9d14172a994cca2a5c92ff2a23f4e029d8b8d129689b07293a71f92931c02929135dcf28f77bf628e7344628c747de28a985ec2899f5ac28945504287facfb28727a4427cddfab27c49a3a
  | 7, 6 => 0x40b084f1407c8821406ff8b6406732c93f6e21d43f66c3a93f1495483e4b1ee13e2525023e02b9c43dc4c6ca3dc024353dbcd7213da1925e3d8a41553d7d44913d6d90453c799cf33c763adf3c6f7c3c3c5a87423c2e3a943c1464d73bdd40a63bbfd1513b56b80b3af7f12a3a619ab63a3fb75d3a3938693a12801f39cae2fd39c3ebeb39529d453927368d3926d0fb390fc926390150a3388cd0873881aa1c38095fd837235dc336c2c61036b585e236b4cd4d36ae23583675ac15365233a235d2ac5934a481ec349c32e334875c15347febe2347c9b2f345b762c3447f7b23422af8e3416970032f7a62632efd1de32b0d2f1327e91ab327dfa0532607e9c
  | 7, 7 => 0x4d9881ef4d745a754d2437704d23f2344cf0e27f4cdeec904c8d97b04c83a5fa4c30b8a94bdef1464ba1a81c4af7ca6349e1d71549dd75b749dc731d496f69e7496638ed48eba98648a6f855485aadf048471d164740aba6472c79c2472878c5470c69ff46d6bdf946ccef2a468e74ce4634331746163cbf4606bc5345ec0c414598f8e7458bae0945744023455bb31c45553f88452921ef44f1bd3d44e90a1544e89d0944bd016e446036eb445e0ad843d5c85c43c02be1434ed347434e2aa4428bfec14289057642671da6424d1e5142281bed421dfd194211d02241fe401641add908412a71bb4128b85840f764a340f555e240ec2fb740e7373240c821be
  | 7, 8 => 0x60eb032f60ad96c6601628c46013efa75fe8db155fd6473d5fbf91bb5f8fb3395dfd2e695dd98a345d9d998a5d81b6995c19f3645c09abb45bf9ce315bf3cfaa5be9bf4c5bcfa0de5b2f385c5b21f82e5b0e71645ac4b2d55aa9b19959fde2ca59c7dc1a59b50b9858b8e62658abd5f6586e969a57b01d0d56fee7b256b3893555eca32755e8acb95574ae3e54aff8ce5497707f5442c4755422d80d5406d71e53e2c529538940e052e892b3529eb812529265b75205269551e58c5251d60f3151b27c0b51413f6d50dcb163508cb812506e55dd50495e4250145d9c4fce385c4f7e7cf44f794c924f3dc68f4f0b2e724e8f5bf94e6507c84e3dff634df743f2
  | 7, 9 => 0x82b9ab558266625e800163fe7f7740317f16c98d7eb5b3787e3a8bc17e1a41d17e0913087dd0fff87d5c7fdc7d2177ed7caee35a7b6994847b35cfc17a18cae8796f10ab7929a6147911f3f078af36c178273e6277e3d2917791050e7756b3d075fe789e75bb765a75b65fd3756ed074743ee0ce72b66a127154a61b7154545870f0696570d40c7e708f81346fb99b076f0d31046da735336cf2899a6c8a5b1b6bc734426b56c21268cf74db6889e073686eb7e967dfa94066e9484066680d9666028f3c6546fc19651a5e0d650c761a64e4a61b640b0b2163f4363763e0daa363794d0762f9466b62e9a1cf62c968e262c734b962c37339626fbeda615284dd
  | 7, 10 => 0xd119fa68c8c84686c7211be5c18d666cbcac7970ba1a5619b846c6edb5c72fceb55bb435b4cd11d0b47ea17ab34a013ab2df2d80b21ad128b03607c1adc0bf04acb27933ac65e7a8ac013418a9c19100a93de178a872fa8ea5c85307a5a23351a363877ba23c6f93a1194dd79ec525f09e57715f9e36c5729de3e15b9cf785229adddd159a9a9c9d9a552cae9a1ae87b99f074099655e634960ed426943e2f7c93c53f13937bc7e491d10b019148ac6d9110fd658f8fa83c8f89be728ef1f2d68e51afca8c5933248c384a3688f0527d88db1f0e86cc72ee8687d549867d885d8645f2558576cc7384e0a4b3847892e483e9d2f5839770f68334e44f831cc392
  | 7, 11 => 0xeb477ce2e5d3c32ddda7b50cd85153c2d64c5e49d39c51fe
  | 8, 0 => 0xbb540450b0609310abeb7b10ab35a530a944c7d0a7c280e0a7b81a90a79ceff0a6e173a0a4627ff0a332f510a2c15650a1fa6d609de22d109d68ccf09b19a3509362f2508f35af2089092cb088e2d480833f08107c4f17b078c230207778738074f616d072f7f9a06f85203069910f8068a02260674480d066678db0630f1ee060e483705dedabf0542e9eb053879fc04dcbd2404d9263804c06354048b09aa0449746d03b7b653039fa6b50373a729034fb32f0335e21d030b9f2e02c61e3b02b2e7c002aad2c5029f3d0302364b0c02211b0c0207384501dbcf08012c952501203cb5011ae94c00e490f200e34df100ddf2a300cfb35b0028e6e600274461
  | 8, 1 => 0x18d249fc18668b0217beeb92179e92531795e89717483212166637bb165c071915d5932115c9f8f4151fd8b114e4c638143b447a13e03d4013d5d67113b9b2991398ef50137eadc713741cbf136e7e0313525e1413172ba712afea6012859ef0127e084312125046120d0f3e1203cd3d12034bf411f56dd811f2fca411aa665d11a74fbc1134d98b1133706110fb98ac10cf47f71081f41a100673930ff72b020fd78a7a0fccaf800fc3b1df0f3fa5900f3ad1d20f0eb80d0ebf39420ebc67fb0e5a47ce0e0eabe20e0815b50dd52f760dcb36fc0dadfa5a0d82bce40d4b7f020d3268a60c7be21b0c773f860c5d09e50c51f0e90c3965cf0c0d30c80bfe0a83
  | 8, 2 => 0x2a56ef152a23fcd82a134ad92a03bd0c29cf964b29c14690292cd5a028f77bf628e43b1e28d33cda28c93b4a28c7ba93286ba29d281f543527b71d74279ef9052788a41f27700177264ef7d7263c19f42629e4ba2617efd5261184d22603f20d25b8ea7e2592bbe8254a64ef25050bbd24ebbc0224582c842406283b23d66c0123c8f7f1237cdf752337f35b22cbe4a521bca95921973671211ed8782073dbac20413c611f598dcd1f54e0291f521a9e1f1de2f31d6cc1251d29cf891cf51ab41ceb37d71cca14431c4f9d401b23c1681afe2ed51aea0a4d1ac0a6871a8a871e1a69146e1a23b7671a0a904719d93785191da051190c087619056fde18f69717
  | 8, 3 => 0x3fb6052e3f96d4a93f3c68383f2f8ff33e70b6583d5b38783d4653de3d421e443ceb48163c82caf53c5a87423c1a0eb13b6409d33b6203c23ab903833a93fdb638e1339038b59803378e462f37839df337599ab236b8da2f3681c02036703f89360eea82360b2631353ad8eb351f28e73517af4534875c15343d60ba340a2dc33380ffa732f7a62632b0d2f1321af59831cd2cc231caa44b316461b031579351313616a930f8a76830ef0df930be633530a3dd942f2a78582f0cf3a02efa42272ecb0af82eaf12402e5ad0f42e4d59812dc2dfc42d8ab2772ccb26342c54b4db2c07c3d52b7606152b61d0852b44983c2ae1f8ba2adb030f2a92cbe42a709c15
  | 8, 4 => 0x5df314645d220a4f5cd9d4965c19f3645c09abb45be9bf4c5b104e755b03cc9f59ae2624596d879458afec955709eed657071c3856bc14ea563eb452561ff84d55cccda355b5695755802c59555817c954c402305497707f548865cf53af9a6d52f4ce405146eedb4fd5168d4fb656414f3dc68f4f0b2e724ef8d9b44ea4dd984df743f24d625a1e4d1f0d0a4b8bd0864b68370a4a91f7fa48c49ed048262bfc47fa03ff47aa86504719203d467d24f3465f8381462a81b745ec0c41458bae09455186bb454ab35b4518904744cc33124464ac9d4328eb01428905764273a13c426ce2424210a9cf41a5e6104129e34b40fbaa5140c7e707404f1c0b404bf199
  | 8, 5 => 0x904481bd8e51afca8dbb17a38836d17685618e778379858d8335bccb8059a252800163fe7f07cb617e22d36f7e1a41d17df89e587cd1c3137caee35a7c6652a27c5cd0ed7c5139427bf5a68f7ba151157b6994847b560a617a915ed179eed83c78684b4e770394487610422375a338447579939174b531aa739aba4d716e180b712eded3712464306ffad12e6fdeeb236efb5b9c6ee24f846c9dac1a6c7230226c3fb0cc6c21c35c6ab65cf36aa6156168cac957687be4eb67fd978d661c891c657e3cb165386bc5650d0185640b0b2163e0daa363794d07611f4c9560e283726067bfc35ffebdc45fe8db155f8fb3395f0070025ec4e5225e46c38d5dfdfb1f
  | 8, 6 => 0xf4ea3e47d85153c2d7575791d6d9413cd64c5e49d5785759d4f48d21d134612bd12c9509c8056c20c4c3a943c2f82f95c2054b3fc18d666cb4cd11d0b1c7f7b8aa8f5ebaaa83b7faa9dcb0daa9167427a850758ba5979a20a4c972f6a2dc573ea2b5914ca2856c099e57715f9a1ae87b99563c299953801d973ed5bb9415222e92251e76
  | 9, 0 => 0xf4ea3e47c2f82f95aa83b7fa904481bd6aa6156163e0daa35c19f3644328eb013d421e44343d60ba31caa44b30be63352efa42272eaf12402a92cbe419d9378515d5932112859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xeecceecc00000000cccccccc00000000f0f0f0f0f0f0f0f00000000000000000aaaaaaaaaaaaaaaa0000000000000000ff00000000000000ff00000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cccccccc00000000cccccccc00000000aaaaaa00aaaa0000aaaaaa00aaaa0000ffffffffffffffff0000000000000000
  | 0, 1 => 0xf0f0f0f0f0f0f0fffffffffffffffffff00ff0000000000ff00ff0000000000ffffffff00000000ffffffff00000000ff000000ff000000ff000000ff000000ccccccccccccccccccccccccccccccccaaaaaa00aaaaaa000000000000000000ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00
  | 0, 2 => 0xfafafafafafafafa0000000000000000fcfc0000fcfc0000cccc0000cccc0000c0c0c0c0c0c0c0c00000000000000000ff00ff00cc00cc00ff00ff00cc00cc00ff00ff0000000000ff00000000000000cccccccc00000000cccc000000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffff0000ffff00000000000000000000
  | 0, 3 => 0xaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a03333333333333333333333333333333300ff00ff00ff00ff00ff00ff00ff00ff00000000ffffffffffffffffffffffffffff0000ffff0000ffff000000000000e0e0e0e0e0e0e0e000000000000000000000ffff0000ffff0000ffff0000ffffa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
  | 0, 4 => 0xaa00aa00aa00aa00aa00aa00aa00aa00cccccccccc000000cccccccccc000000ff00ff00ff00ff00ff00ff0000000000ffff000000000000ffff000000000000ff00ff00ff000000ff00ff00ff000000ffffffffffff00000000000000000000ffff0000ffff0000cccc000000000000ffffffff000000000000000000000000
  | 0, 5 => 0xff00ff00ff00ff00ff000000ff000000f0f0f0f0f0f0f0f0f0f00000f0f00000cc33cc33cc33cc33cc33cc33cc33cc335555555555555555fffffffffffffffffafafafafafafafafafafafafafafafa55555555555555555f5f5f5f5f5f5f5f0000000000000000ffffffffffffffffffaa0000aaaa0000ffaa0000aaaa0000
  | 0, 6 => 0xeeeeeeee00000000eeeeeeee0000000088888888888888888888888888888888eeeeeeeeeeeeeeee0000000000000000aa00aa0000000000aa00aa0000000000ff00aa00ff00aa00ff00aa00ff00aa00aaaa0000aaaa0000aaaa0000aaaa0000eecceecc00000000eecceecc00000000cc00cc00cc00cc00cc00cc00cc00cc00
  | 0, 7 => 0xf0f0f0f000000000f0f0f0f000000000fffffffff0f0f0f00000000000000000ffffff00ffffff00ffffff00ffffff0000000000ffffffff0000fffffffffffff0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0cccc0000cccc0000cccc0000cccc00005555555555555555555555555555555533333333cccccccc33333333cccccccc
  | 0, 8 => 0xffffffffaaaaaaaa0000000000000000ffff0000ffff0000cccc0000cccc0000aaaaaaaaaaaaaaaa8888888888888888cccccccccccccccc0000000000000000ffffffff00000000ffff000000000000aaaaaaaaaaaaaaaa00aa00aa00aa00aaaaaaaaaaaaaa0000aaaaaaaaaaaa0000ffff0000f0f00000ffff0000f0f00000
  | 0, 9 => 0x33333f3f33333f3f33333f3f33333f3f0ff00ff00ff00ff00ff00ff00ff00ff0f0f00000f0f00000f0f00000f0f00000ccccc0c0c0c0c0c0ccccc0c0c0c0c0c0f0f0f0f0f0f0f0f0f0f0f0f000000000ff00ff0000000000cc00cc0000000000aaaaaaaa00000000aaaaaaaa00000000eeeeeeeeaaaaaaaa0000000000000000
  | 0, 10 => 0xaa00aa00aa00aa000000000000000000ffffffffccccccccffffffffccccccccff00ff00ff00ff00cc00cc00cc00cc00f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0cccccccccccccccccccccccc00000000aaaaaaaaaaaaaaaaaaaaaaaa00000000aaaaaa00aaaaaa00aaaaaa00aaaaaa00ffaa0000ffaa0000ffaa0000ffaa0000
  | 0, 11 => 0xe0e0e0e0a0a0a0a0e0e0e0e0a0a0a0a0cccccccccccc0000cccccccccccc0000fcfc0000fcfc0000fcfc0000fcfc0000ffffffff00000000cccccccc00000000eeeeaaaaaaaaaaaaeeeeaaaaaaaaaaaaeaeaeaeaaaaaaaaa000000000000000033333333ffffffff33333333ffffffffffaaffaaffaaffaaff00ff00ff00ff00
  | 0, 12 => 0xffffffff00000000ffffffffffffaaaaffffaaaaffff0000ffff0000aaaa0000aaaa00000000000000000000fffffffff0f0f0f0ffffffff00000000f0f0f0f00000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ff0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ff00ff0000ff00ffff00ff0000ff00ff
  | 0, 13 => 0xffccffcc00000000ffccffcc00000000ffccffcc00000000cccccccc0000000000ff00ff0000000000ff00ff00000000f0f0f0f0f0f0f0f0f0000000f0000000fffff0f000000000fffff0f000000000ccccccccc0c0c0c0ccccccccc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ffff0000f0f00000ffff000000000000
  | 0, 14 => 0xffc0ffc0ffc0ffc0ff00ff00ff00ff00ee00aa00ee00aa00ee00aa00ee00aa00fff00000f0f00000fff00000f0f0000055aa55aa55aa55aa55aa55aa55aa55aaccccc0c0ccccc0c0ccccc0c0ccccc0c0ffffffff00000000ff00000000000000eeee0000eeee0000eeee0000eeee0000ff00ff0000000000ff00ff00ff00ff00
  | 0, 15 => 0xf000f000f000f00000000000000000003333cccc3333cccc3333cccc3333ccccffc0ffc000000000ff00ff0000000000ff00ff00cc00cc00ff00ff0000000000ffffffff00000000ff00ff0000000000ff00ff00ff00ff000000000000000000fff0fff000000000ff00ff00000000005f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f
  | 1, 0 => 0xffff0000ffff00000000ffff0000ffffccccc0c0ccccc0c0cccc0000cccc0000f0f00000f0f000000000000000000000cccccccc88888888cccccccc000000003333ffff3333ffff3333ffff3333ffffaa55aa55aa55aa55aa55aa55aa55aa55ffff0000ffff0000ff000000ff000000fff0fff0fff0fff0ff00ff00ff00ff00
  | 1, 1 => 0xf0f0c0c0f0f0c0c00000000000000000ff00ff00aa00aa00ff00ff0000000000ffffffffcccccccc0000000000000000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e00303ffff0303ffff0303ffff0303ffff0f0f0f0ff0f0f0f00f0f0f0ff0f0f0f03f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3fff00ff00000000000000000000000000
  | 1, 2 => 0xfff0fff000000000fff0fff000000000cccccccc88888888cccccccc88888888ff00aa0000000000ff00aa0000000000ffff0000aaaa0000ffff0000aaaa0000cccccccccccccccccc000000cc000000f000f000f000f000f000f000f000f000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0fff0fff0fff0fff00000000000000000
  | 1, 3 => 0xaaaaaaaaaaaaaaaaaa00aa00aa00aa00ffffffffff00ff000000000000000000aaaaaaaaaaaaaaaafffffffffffffffff0f0f0f00f0f0f0ff0f0f0f00f0f0f0fa0a0a0a0a0a0a0a00000000000000000cccccccccc00cc00cccccccccc00cc00aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0eeee0000eeee0000cccc0000cccc0000
  | 1, 4 => 0xf0f0f0f0f0f00000f0f0f0f0f0f0000000000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00ff0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0a000a000a000a000f0f0f0f0f0f0f0f0ffffffffffffffffe0e0e0e0e0e0e0e0a0a0a0a0a0a0a0a0ff00aa00ff00aa00ff000000ff000000
  | 1, 5 => 0xff00ff0088008800ff00ff0088008800f0f0f0f0f0f0f0f0f000f000000000000000ffffffff00000000ffffffff0000aaaaaaaaaaaaaaaaaa00aa000000000000ff00ffffffffff00ff00fffffffffff0f0f0f0f0f0f0f03030303030303030ffa00000ffa00000ffa00000ffa00000ee00ee00ee00ee00ee00ee00ee00ee00
  | 1, 6 => 0xffff0000ffff0000ffffffffffff0000ffff0000ffffffffffffffffffff5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5afffffffff0f000000000000000000000ffffffffffffffffffff0000ffff0000cccccccccc00cc00cc00cc00cc00cc00ffccffccffccffcc0000000000000000cccc3333cccc3333cccc3333cccc3333
  | 1, 7 => 0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaffffffffaaaaaaaaaaaaaaaaaaaaaaaa555555555555ffff555555555555fffff0f0f0f0f0f0f0f0fff0fff0fff0fff0eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa0505050505050505ffffffffffffffffffffffff0000000000000000ffffffffaaaaaa00aaaaaa00aaaa0000aaaa0000
  | 1, 8 => 0xff000000ff000000ff000000ff0000ffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffffff00000000cc00cc0000000000cccccccccccccccc8888888888888888fffffffffffffffff0f0f0f0f0f0f0f0aaaaaaaaaaaa8888aaaaaaaaaaaa8888ffffffffffffffffffffffff0000000000ff00ff00ff00ffffffffffffffffff
  | 1, 9 => 0xcccccccccccc8888cccccccccccc8888ffffffffffffffffff00ff00ff00ff00cccccccccccccccccccccc00cccccc000000000055555555ffffffffffffffffff00ff0055005500ff00ff005500550011ff11ff11ff11ff11ff11ff11ff11ff0000000000000000f0f0f0f0f0f0f0f0ffff00ffffff00ffffff00ffffff00ff
  | 1, 10 => 0xf0f0f0f0f0f0f0f5f5f5f5f5f5f5f5fccccccccffffffffccccccccffffffffffffffff00000000f0f0f0f000000000cccccccccccccccccccc000000000000ff00ff00ff00ff00cc00cc00000000000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0affffffffffffffff00000000ffffffffaaaaaaaa000000000000000000000000
  | 1, 11 => 0xfff0fff0fff0fff0fff0fff0fff0fff0dddddddddddddddddddddddddddddddd44444444444444444444444444444444ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8fffff0f0fffff0f0ffff0000ffff0000ffaaffaaffaaffaaffaaffaaffaaffaafffff0f0fffff0f0fffff0f0fffff0f0333333333333333333ff33ff33ff33ff
  | 1, 12 => 0xaaaaaaaaafafafafaaaaaaaaafafafaffffffffff0f0f0f0fffffffff0f0f0f0ffffffffffffffffaaaaaaaaaaaaaaaa33333333000000003333333300000000ffffffffff00ff00ffffffffff00ff00ffffffff00000000ffffffff0000ffffff00ff00ffffffffff00ff00ffffffff000000000000ffffffffffffffffffff
  | 1, 13 => 0xfff0fff0f0f0f0f0fff0fff0f0f0f0f0fcfcfcfcfcfcfcfc000000000000000033333333333300003333333333330000ffffffff00330033ffffffff00330033eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffffaaaaaaaaffffffff00000000aaaaaaaaaaaaaaaaaaaa0000aaaa0000ffffaaaaffffaaaaffffaaaaffffaaaa
  | 1, 14 => 0xccccccccffffccccccccccccffffccccffccffcc00000000ff00ff0000000000ff00ff00ff000000ff000000ff000000ccccccccccccccccccccccccffffffffaaaaaaaaaaaaaaaa8888000088880000fff0fff0ff00ff00fff0fff0ff00ff00ffffffffffff0000ffffffffffff0000fff00000fff00000ff000000ff000000
  | 1, 15 => 0xffffffffaaaaaaaaffffffffaaaaaaaacccccccceeeeeeeecccccccceeeeeeeeffffaaaa00000000ffffaaaa00000000fff00000fff00000fff00000fff0000000000000ffccffcc00000000ffccffccee00ee00cc00cc00ee00ee00cc00cc00ffffff00ffff0000ffffff00ffff000055505550555055505550555055505550
  | 2, 0 => 0xffccffccffccffccffccffccffccffcc00000000aaaaaaaa00000000aaaaaaaafcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcaaaaaaaaaaaaaa00aaaaaaaaaaaaaa00f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0333333333333333333333333fffffffff000f00000000000f000f00000000000ffccffccccccccccffccffcccccccccc
  | 2, 1 => 0xffffffffffffffffa0a0a0a0a0a0a0a0ccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000cccc0f0f0f0f0f0f0f0f0f0f0f0f00000000f0f0f0f0f0f0f0f0f000f000f000f000ffffffffffffffffcccc0000cccc000055555555555555550000000000000000fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
  | 2, 2 => 0xffffff00ffffff000000000000000000ffffffffffffffffffff000000000000ffffffcc00000000ffffffcc00000000ffffffffffffffffccccccccccccccccfefefefe00000000fefefefe00000000aaa0aaa0a0a0a0a0aaa0aaa0a0a0a0a0fffffffff0f00000fffffffff0f00000eaeaeaeaaaaaaaaaeaeaeaeaaaaaaaaa
  | 2, 3 => 0xfffff0f0fffff0f0000000000000000000ffffff00ffffff00ffffff00ffffffffffffffffffffff00ff00ff00ff00ffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ff0f0f0f0f0f0f0f0f0f0f0f0f0f000000f0f0f0f0f0f0f0f0000000000000000
  | 2, 4 => 0xff00ff00f000f000ff00ff00f000f000aaaaaaaaaaaaaaaa88888888000000000000000000000000fffffffff0f0f0f0f0f0f0f0a0a0a0a00000000000000000ffffffffaaaa00000000000000000000cccccccccccccccccccc0000cccc0000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0fffffffffffff0f00000000000000000
  | 2, 5 => 0xfffffffffffffffff0f00000f0f00000ffffffffffffffff5555555555555555ffffccccffffccccffffccccffffcccceeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaffff0000fafa0000ffff0000fafa0000cccccccccccccccccc00cc00cc00cc00ff00ff00ffaaffaaff00ff00ffaaffaaff00ff00ffffff00ff00ff00ffffff00
  | 2, 6 => 0x1111ffff1111ffff1111ffff1111fffffafafafa00000000fafafafa00000000000f000fffffffff000f000fffffffffff00ff000000ff00ff00ff000000ff00aaaaaaaaaaaaaaaa00000000aaaaaaaafafafafafafafafaaaaaaaaaaaaaaaaaffaaff00ffaaff00ffaaff00ffaaff00ffaa0000ffaa0000ff000000ff000000
  | 2, 7 => 0xee00ee00aa00aa00ee00ee00aa00aa00ffff0000ffff0000ff00000000000000ccccccccc000c000ccccccccc000c000aaaaaaaaaaaaaaaafafafafafafafafa05050505050505050505050505050505ffc0ffc000000000ffc0ffc000000000aaaaaaaaaaaaaaaa2222222222222222aaaaaaaaaaaaaaaaffffffffaaaaaaaa
  | 2, 8 => 0xff00ff00aa00aa00ff00ff00aa00aa0033ff33ff33ff33ff33ff33ff33ff33ffffff0000ffff0000fff00000fff00000ffffffffffffffffcc00cc00cc00cc00ccccccccddddddddccccccccddddddddffffffffffffffffff000000ff00000033333030333330303333303033333030f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0
  | 2, 9 => 0xff00ff00ff00fffffffffffafafafa0000000000000000ccccccc0ccccccc0ccccccc0ccccccc0ffffffff11111111ffffffff11111111aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0111111111111111111111111111111115555555550505050555555555050505000ff00ff00ffffff00ff00ff00ffffff
  | 2, 10 => 0xfff0ff00fff0ff00fff0ff00fff0ff0000005555000055550000555500005555ffffffffffffffff0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0fafafafafafafafaffffffff88888888ffffffff88888888ffffaaaaffff0000ffffaaaaffff0000ccccccccccccccccccccccccc0c0c0c0cccccccccccccccccc00cc0000000000
  | 2, 11 => 0xffffffff55555555ffffffff55555555ff00aa00ff000000ff00aa00ff0000000000ffaa0000ffaa0000ffaa0000ffaaaaaaaaaaaaaaaaaa0000aaaa0000aaaaaaa0aa00aaa0aa00aaa0aa00aaa0aa00fcfcfcfcfcfcfcfccccccccccccccccc55555555555555555500550055005500eeaa0000eeaa0000eeaa0000eeaa0000
  | 2, 12 => 0xffff0000ffaa0000ffff0000ffaa000000000000ffffffff00000000ffff0000ff00ff00ff00ffffff00ff00ff00fffffffffafa00000000fffffafa000000000f0f0f0f0f0f00000f0f0f0f0f0f000003030303030303030303030303030303ff00fa00ff00fa00ff00fa00ff00fa00ccccccccccccccccccccffffccccffff
  | 2, 13 => 0xffff000000000000ffff0000ccccccccccccc0c0ccccccccccccc0c0aaaaaaaaaaaaaaaaaaffaaffaaffaaffffff0000ffff0f0fffff0000ffff0f0faaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0afefefefefefefefe0000000000000000f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f100ff00ff0fff0fff00ff00ff0fff0fff
  | 2, 14 => 0xccccccccccffccffccccccccccffccff00000000000000005555555555555555ffffffffffaaffaa0000000000000000ffff0000ffff0000ffff0000aaaa0000cccccfcfcccccfcfcccccfcfcccccfcfff00ff000f000f00ff00ff000f000f00ffffaa00ffffaa00ffffaa00ffffaa00ffff0000ffffffffffff0000ffffffff
  | 2, 15 => 0xcccccccccccccccccc88cc88cc88cc8800000000ffffffff0000000000000000eeee0000aaaa0000eeee0000aaaa0000ff00ff00aa000000ff00ff00aa000000fffffff000000000fffffff000000000ffff1111ffff1111ffff1111ffff1111ffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000
  | 3, 0 => 0xe0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0ff00ff00fc00fc00ff00ff00fc00fc00ffff0000a0a00000ffff0000a0a000000000ffff0000ffff3333ffff3333ffffffee0000ffee0000ffee0000ffee0000cccccccccccccccccccccccc88888888cc00cc0000000000cc00cc00000000003333333333333333ffffffffffffffff
  | 3, 1 => 0xccc0ccc000000000ccc0ccc000000000ffffffffeeeeeeee00000000000000000fff0fff0fff0fff0fff0fff0fff0fffffff0055ffff0055ffff0055ffff0055ff33ff33ff33ff33ff33ff33ff33ff333300330033003300330033003300330055555555000000005555555500000000ffffffffffff0000ffffffff00000000
  | 3, 2 => 0xffffffff00000000fff0fff000000000fff0fff0fffffffffffffffff0f0f0f00000000088888888000000008888888800000000aaaaaaaaaaaaaaaaaaaa000000000000f0f0f0f0f0f0f0f0fffffffff0f0f0f055555555555555554444444444444444fafafafafafafafaf0f0f0f0f0f0f0f0
  | 3, 3 => 0xccccccccfcfcfcfcccccccccfcfcfcfcf0f0f0f0f0f0f0f0c000c000c000c0000000fff00000fff00000fff00000fff0ffffffff00000000ffffaaaa00000000ff00ff00cc000000ff00ff00cc000000f0f0c0c0f0f00000f0f0c0c0f0f000000000ffff0000ffff0000ff000000ff00eeeeeeeeeeeeeeeecccccccccccccccc
  | 3, 4 => 0xfff0f0f0f0f0f0f0fff0f0f0f0f0f0f0ffffffffffffffff000000000f0f0f0fffff0000ffff0000ffff0000ffffffffff00ff00ee00ee00ff00ff00ee00ee00ffffffffffff0000ffff0000ffff0000ffffffffffffffffff00ff0000000000f0f0c0c0f0f0c0c0c0c0c0c0c0c0c0c0cccccccccccccccccccccccccc00cc00
  | 3, 5 => 0xffff0000ffffff00ff0033003300ff00ff0033003300ffccffccffccffccff00ff00ff00ff00ccccccccc8c8c8c8ccccccccc8c8c8c8555555ff555555ff555555ff555555ffffffffffaa00aa00ffffffffaa00aa00aaaaaaaaffffffffaaaaaaaaffffffffcccccccc00000000cccccccccccccccc
  | 3, 6 => 0xffaaaaaaffaaaaaaffaaaaaaffaaaaaa00003333000033330000333300003333cccc000000000000cccc000000000000aaaaffffaaaaffffaaaaffffaaaafffffafafafaaaaaaaaafafafafaaaaaaaaaa000a000a000a000a000a000a000a00000aa00aa00aa00aa00aa00aa00aa00aa0000ffff0000ffff0000ffff00000000
  | 3, 7 => 0xafafafafafafafafafafafafafafafafeeeecccceeeecccceeeecccceeeeccccfffcfffcfffcfffcfffcfffcfffcfffcfcccfcccfcccfcccfcccfcccfcccfccc00000000cccccccc00000000cccccccceecceecceecceecceecceecceecceeccbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb88888888888888880000000000000000
  | 3, 8 => 0xffffffccffffffccffffffccffffffccffffffffffffffff3333333333333333fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ccccccccccccccccffffffffffffffffffffffffeeeeeeeeffffffffeeeeeeee0000000000000000cccccccccccccccc0000aaaa0000aaaa0000aaaa0000aaaaffffffffffffffffcccccccc00000000
  | 3, 9 => 0xf0f0f0f000000000f0f0f0f00000000000f000f000f000f000f000f000f000ff0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ffccffccff00ff00ffccffccff00ff00ffaaffaaffaaffaa0000000000000000ffffffffffffffff0000ffff0000fffff0f0000000000000f0f0000000000000000000000f0f0f0f000000000f0f0f0f
  | 3, 10 => 0xffffccccffff0000ffffccccffff0000fffff000fffff000fffff000fffff000ffffffffffffffffc0c0c0c0c0c0c0c00000000000000000ffffffff00000000aaaaaaaa88888888aaaaaaaa88888888ffff3333ffff3333ffff3333ffff3333ffffffffff000000ffffffffff000000ffffffffcccccccccccccccccccccccc
  | 3, 11 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0affffffffccccccccffffffff00000000ffccccccffccccccffccccccffccccccffffffaaffffffaaffffffaaffffffaaffff0000ffff0000ffffffffffffffffffffffffffffffffffffaaaaffffaaaaffffccccccccccccffffccccccccccccffffccccffffcccccccccccccccccccc
  | 3, 12 => 0x33330000333300003333000033330000ffff0000ff000000ffff0000ff000000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c00f000f000f000f000f000f000f000f00ffffccccffffcccc0000000000000000cc000000cc000000cc000000cc000000a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a80000000000000000ffff0000ffff0000
  | 3, 13 => 0xffffffffffffaaaaffffffffffffaaaaffffffffffffffffffffffffff00ff00ffffccccffffccccffff0000ffff0000eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaf0f0f000f0f0f000f0f0f000f0f0f00088880000888800008888000088880000ffffaaaaffffaaaa0000000000000000ffffffffffccffccffffffffffccffcc
  | 3, 14 => 0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf00000ffffffffffff0000fffffffffffffffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaaff55ff55ff55ff55ff55ff55ff55ff55a0a0a0a000000000a0a0a0a000000000ffaaffaaaaaaaaaaffaaffaaaaaaaaaaf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
  | 3, 15 => 0xffffffffffffffffffffffffffff0000ffff0000000000000000000000000000ffffa0a0ffffa0a0ffffa0a0ffffa0a0fffffff0fffffff0fffffff0fffffff0ffffffff00000000ffffffffffffffff00ff00ff00ff00ff0000000000000000ffffffffcc00cc00ffffffffcc00cc00fafa0000fafa0000fafa0000fafa0000
  | 4, 0 => 0x50505050505050505050505050505050c0c00000c0c00000c0c00000c0c00000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x240e0080601540e008190180550240e0081805d40d02016054055024140080601541300c1204410503c090380201540d0300b0180a50240801c0601540400c02004005
  | 6, 0, 0 => 0x240800c020800560340900c2d0440060b009038030080060240e0ac02060006034090200b0a80660a409038020440660342800c0b09c0060240e00c260440060900800c0b08805606c2500c0b0442060902300c0b0442260200300821044206034090201f0780660340b074190180560701b0200302c116034090200b068056
  | 6, 0, 1 => 0x343d0300b0180560a40d0cc0302c3260200302c110f010606c0800c110782060900800c0b044226034080ec3a0e400603c0d0200b0640560240e02c200180560240800c110e00060240e00c120440060240800c370d83560342800c0b0d00060343302c320000660340902c1f074066024030c4300440060342f0b80b044106
  | 6, 0, 2 => 0x345000c27078006034081341113c0060340902c11138006034081344c0440060242512c0b0442060340c00c0b004006024030084a0440060240800c021244860240e00c020444760340800c4611444610c0800c1107810610c0800c120441060340902c1d1080660240e00c0210400603c0d0240802c1f6100080fc0b0443e6
  | 6, 0, 3 => 0xa409038030445960240e1840b1240060246000c0b0440060240e17c02044006034090205e0180560385d00c0204400602408170110184460240e00c5b00800603409020030085a60240e04459000066034091600b018576158090200201805603409154540444460240812c530442060240e00c0b1482060340c00c51078006
  | 6, 0, 4 => 0x200204419080066024031b8300440060340800c461100560240e00c021140060340902c6d018056034090206c02c0560343300c020c80061ac0e1340b044006024080fc6a0443e603408174690000561a00800c0b0442060240807867018056034660200b018656190090200b18c0560240e00839188006034090380b018056
  | 6, 0, 5 => 0x340800819018056034031d80b0c80061d40e0fc0b0440060340900c0b1d00060340813473044006024081c80302c0560240e00c020442260b00d0240807806610c0802c110400660340800c710d835603408174690440060247000c020440060246f00c300e4006034090200206017606c0802c110800660340802c16018056
  | 6, 0, 6 => 0x38031c4020440060388100c02044006034090200207c066034092000b1fc0560340800c111f80060a40d0300302c5160a40d1400302c2760247d00c0b0440060247c00c020440060247b02c111e8066024081e40b0180560380300821044006034090200b1e0176034091dc0b0180560b00d0240b0740660341b0200b018056
  | 6, 0, 7 => 0x2408008112340660240e23002044006034081a41122c0060240802c11228006034081741122400602408008112200660340800c0b0448760240e0fc0b0180560240e00c020440060240e1840204400603408218110008560a4090500300811603409020840180560b00f034090200b6034080ec1120c0060340900c0b208006
  | 6, 0, 8 => 0x700902003008056024082700b044006034090200b05c9b60240e00c9a0440060240e0fc0b264006034090940b0180560340802c98018056024970200b0180560240800c961244760349500c0b0c8006250081840b124006034090200324c0560340924891044906034090200b23c056034092380b0180560242502c11080066
  | 6, 0, 9 => 0x340802c180641760240e008112200660b00d024080080662880903802044006034090200b284056034092800b0180560240e00c0227c0060246f0200b0180560a4091bc030c01160240e00c02144006034090201e0180560240e02c390800660240e02c11278066274290240e00c0260a40e00c020441960240e02c62080056
  | 6, 0, 10 => 0x34090381e0180560342f02c110400660240818496124006034a900c0b09c0060241300c120440060340802c1f064066034092a08c0d80060900829c0b1040060240817c0212400603c0d0240802c0560900800c11078226298090200302c116034092940b0440060340902002290056034090200b28c0560240803802018056
  | 6, 0, 11 => 0xa409038030081160240e008000180560a4091c0030081160340900c302c40562500e00c020440060340800cb0044006024af00c020440060240e2b80b0442060900829c0b0442260240e0081129000602408008110800660200302c112b40060240e00c0b2b020603c090380b0442060240302cab080056034090200b2a8056
  | 6, 0, 12 => 0x2e80d0240802c1860240800c0b044b9600009038020180550340c00c0b2e00060200302c112dc20606c0800c0b04420607009020020440662d8430200302c116034090200b2d40060900800c0b044b4602003008190800562cc0e00c020441060340802c190180560240e00cb2044006034090200b060176
  | 7, 0, 0 => 0x34c800c0b044c7001c0d3180800c0b0c80070240800c5c0441e001c090200302cc50440070240e0fc0b04400019c0d0240800c0b31005703409020c30441e019c0d0240800c0b3080073041b0200302c11081c0900c020441d19c0073000d0240802c11019c0d024082fc0b060007034090200302cbe015c0d0240800c0b2f4007034092f00802c11001c0d024032ec0b09c007
  | 7, 0, 1 => 0xa40d0240802c54045c0d0240802c113480070240800c0b34467015c0d0240802c06014d07034090200333c11001c0d024ce02c111887a70340800c0b04419089c0d0240302c99074007034090200333411001ccc034090200302c1170240e00c02044001e9c1c034090200b0440670340932c0302c39001c0d0240302c1132800703409020033240b015c0d0240314c11074007
  | 7, 0, 2 => 0x34d90204d00811001c0900c0b170110740070a409038030fc0b045c0d0240800c113600070240e00c020c011001c0d024c302c11074067034090200b18800015c091bc0800c110780070340908c0b04462001c0d0240802c1135c007034090380335811001c000240800c0208005603409020d502c11019c0d0240804459188007034090200335011001c0d02403008d3044007
  | 7, 0, 3 => 0x3409038031cc11001c0d0208102c11188007034090205d1a411001ce20240800c0b044007024e10380302c11001ce0034090200302c1170340937c920441e001c0d0240800c0b0443e70340902003378dd001c0d024082480b044907024430380302c11001c0d0240800cdc044007034090201107806015ca20a40d0240e02c117034db0200b04400215c0d024da0200b018057
  | 7, 0, 4 => 0x240800ceb0d867001cea0240800c0b124007024033581107467001c0d0240802c110008f7034b30200302ce9041c0d3a03300c0b0c8007034090200302ce7001c0d3380302c110647a7398090203f1a811001c0d0207102c11188007034090200302ce5015c29034090204b02c1170340902003044e4001c0d0240812c0b14800738c090380300811001c0d024030441e074007
  | 7, 0, 5 => 0x240800c0b10467001c0d0200302c19000057034090200325839001c0d0201107862064007034400380302c11001c0d08c0302c11064007024ef0380300811001c0d0240800c0b3b8057034090204d1cc11001c000900800c0b0442260340902003008e9001c0d0240800c113b40073b0090200302c11001c0d2500800c0b1240070340902c1107406015c0d0200304459064007
  | 7, 0, 6 => 0x3e4090380300811001c0d024080441e080067034090200302cf8001c09020033dc1119c007024083d80302c11001c0d024f500c0b04400703409020033d011001c0d0240800c0b3cc007024f20380302c11001c0d0240802c11018d07034090200324c11001cf10900800c0b1040073a80d0240802c06015c0d06c0800c020440070a40d0240800c0b0e5c0d020f000c0b044007
  | 7, 0, 7 => 0x34090380326811001c29034090200b044a470340b0446207419001c0d3f40800c0b0c80070240e00c020441d001c0d0240800c0b05405703c0d0240830c0b045c0d3f00802c110000670240800c0b0446711dc0d0241400c0b00005703409020a702c39001c090200302c113ec0070340900cfa02c11001c0d0240e00c39078007034090200b04462001c090200300839000207
  | 7, 0, 8 => 0x34090201e00006015c0d0242502c110000670a40d3f00800c0b045cc10240812c0b0442070240e00c0b0440018dc09038034040204400703409400030c011001cba034090200302c117034090200b0180515dc0d0240802c11018357398090203f02c110f9c0d0240800c0b07c007034940200b04400019cff0240e00c02044007024970200b04400019c09020033f81119c007
  | 7, 0, 9 => 0x205d00c0b04467001c0902003008114180070a40d2500800c0b045c090200204467000067034084146904419001c0d0240800c0b4100070a40925c0800c0b045c0d0240840c0b04400703c0d0240802c11015c0d0200302c11064007034090200304502001c0d0240802c110d41a7034081840b04419001c0d0200302c461140070240800c0204420019c0d0240802c391e8067
  | 7, 0, 10 => 0x340842c0b04419001c090200300800014d070240302c112ac67001c0d0240802d0a0440670a40d0240800c1e015c29034090940302c117034090200302c05425c0d0242500c0b148007034090200b26400019c0d0240842069044007024430200302ce9001c0941c0e00c02044007034090205304400019cc10240800c0b0e42072740d0240800c0b001c0d0245800c0b09c007
  | 7, 0, 11 => 0x34090200345045111c0d0240800c531480070240844c0302c11001c0d0240e00c0b4480070240802c5c04400019d11024080fc0b044007034090200344002001c0902003354020440073c40d0240802c06015c0d0240800c0b43c0570240802c3918867001c0d0200343811434007034090200215011001c290240800c020446770340902c5515011001c0d0240802c11430007
  | 7, 0, 12 => 0x34090211902c11001c0d0240800c0b234057034090200b00005461c290340900c0b074057034090201107800019c0d0f40c02c111880070340900ca802c39001c0d0240802c1145c067034090200302c39241c0f034090200b044207034090200302c42001c29034090200302c997035160200302c11041c09038030fc02044007454090200302c11001c0d0208c02c11064007
  | 7, 0, 13 => 0x240800ceb0dc36001c0d0240800c02018057024083581119c00019c090200302c4519c007034090200b48462001c0d0240800c0b045207034090200302d1f015c091bc0802c110000670000d0240e02c0601580d0f40302c1147800738c090380326811001c0d0240b0451d07406703409038031a811001c0d024084701146c007034090200b0451a001c0d3a00802c32188007
  | 7, 0, 14 => 0x240800c0b00820015d25034090200302c117034090200b04447491c2903409020030441e70340902c1107400019c0d025070c011188007034b30200302c39041c0d0240800c520780070380302c1106400081c1c304090200302c1173fc940200302c49001c0d0240800c0b0452370200302c3906467001c0d0240800d220000570240800c0b19c20015c0d0240800c91000057
  | 7, 0, 15 => 0x3409020a70441e001c0d3f00800c0b04490703409020030441e05dc290240800cd60446770340902c300447a019c0d4ac0800c0b04400703409020034a839001cd90240e00c020440070a4091bc0800c0b045c090380400c02044007034094a40302c11001c0d0252800c0b0440070340949c0302c00015c0d0240800c0b49800703c0d0240802c00015c090200325811124007
  | 7, 1, 0 => 0x34090200302d33001c090200302c1119c227034090200b4c80026dc0d4c40c00c0b044007034084c00302c00015c0d0240325811074007034090212f02c11019c0d0240302c52074007034090200b044a3001c0925c0800c0b044907034090200b4b839019c0d0240e02c62000057190090200302c11081c0d4b40800c3a000057024080380204400019c09020034b002124007
  | 7, 1, 1 => 0xa40d0200b04462065c0d3f00800c02044007034090200348811001c290240803803008117034090200324411001c0d0240e00c0b3940570340929c0b0441d001c090200302c114d4007034094d00302c11001c0900c020441d0002070340800c0b06444015c0d41c030c0110640070340900ca802c110d5c0d0240e02c39000067034090380302c110f9cf10900800c0b044227
  | 7, 1, 2 => 0x34090bc0302c00015c0d0240800cd60e40070340949c0302c11001c0d024080b92204400703c0d0240802c11001c0d024084f00302c007034090200b0613b001c0d024e100c0b000057034090205e04462001c094e80800c0b044007034090200307939001d38034090200302c0070340800c0b04537001c00034081746904400603409020110787a019c090213600c02044007
  | 7, 1, 3 => 0x352d020030e811001c0d0200302c46044007024430200302c39001c093380302c1119c7a70240302c112ac6d001c000340813473044006034090200302cac001c0d0203300c0b0c8007034090200b14462001c0d0213e00c0b0440072880d024083240b045c090380302c1108010703409020034f411001c29034090380302c397034090200345044015c0d0380302c19000057
  | 7, 1, 4 => 0x34090200304541001c0d0240800c86044007034090214002c11001c0d024034a8110007a73c4240200302c00015c0903803008110e40070240800c0b19c00015c09020110786219c0070242300c0b04467001c56020030081106400703409020031cc39001c0d0213000c0b0440070340900d3f00811001c0d0240802c9f1880070340902c110747a019c0d0242500c02044007
  | 7, 1, 5 => 0x34090200b05c06015c0902c111881d19c0070340951c0302c39001c0d0200302c510640070340902c111886d001c0d1000800c0b0e40070340941c0304546001c0d0240800c0226400703409020030441e241c29034090200b018057035450200302c11001c9d0a40d0200302c1970340900c0b510111e9cff0240302c49074007034090200350c11001c0d0214200c0b044107
  | 7, 1, 6 => 0x34090bc2e02c11001c0d2cc0800c11078107034093680309c1e001c0d0240302c110749072880d0200b04419001d4c0240800c0b044007034090200302d4b001c0d0240800c0b1042270340800c0b27c19001c0d0240800c36528007034090200302d49001c090200317002044007034090200345011111c0900c0b170550440070240e0ac0300811001c0d0240302c11520007
  | 7, 1, 7 => 0x34090200324521001c0d00c0b0446d0640070246f0200300811001cf10900800c0b044007024084146904467001c0d0240800d500440070340900c0b0454f1e9c090200302c1119c0070240800c0204449001c0f034090200b0447a7034090200302c11539c090206102c1119c007034090200353411001ca22740d0240802c007034090200326839001c0d0240315411078007
  | 7, 1, 8 => 0x34090200b3a462001c0d020035600b044007035570300302c11001c000240e00c020440060340800c0b0c956001c0d2514700c0b044007024080081100020019c0d0240800c0b5540570a40d024085500b045d530240800c02044007034090202b02c18001c0d024df248020440070a40d0240802c11019c0d5480800c0b0c8007024080b80b04467001c0d0240800d51044007
  | 7, 1, 9 => 0x24430200304811001c0d0200302c115740070340800c0b0655c001c0d0240800c0b56c007034090cc0302c39001c2903409020a702c1170a40d0240e00c11079c0d024085680b0180570340800ceb1c436001c0d36c081340b0440070341b0200b04462001c0d0200204462064007024e100c0b0e467001c0d0240800c0b564007024082300b04467001c0d0240800c0b344057
  | 7, 1, 10 => 0xf40c00c0b04467001cff0240802c490000670207b2040302c11001c0d0240e02c1100118703409020033ac36001c0d0240335811074007034090206904562001c0d0256100c0b044007304090200b04420019c0d0240800c6a0e4007034090200358011001d5f0240800c02044007034095780302c11001c09038030081100006702443020030441e001c0d1000800c0b264007
  | 7, 1, 11 => 0x34090200b04400491c0d0240302c115a0007035670200302c11001c090200302c11598007034090380348811001c0d0256500c0b044007034090380324411001c0d1000800c11078007034081740302c00015d640240800c0b044007034090200200006015c0d0240802c32018057034090200b04563001ce80200302c3219c007288290340902c11075c0d0205d02c69044007
  | 7, 1, 12 => 0xa4090200b0446219dc09020030dc0b044007034090380302cac001c0d5b00800c0b044007034090200302d6b001c0d0240800c0b4b909703409020eb23036001c0d0393e00c0b0440070a40d0240800c02015c0f034090380b0440070250700c3004467001c0d0240302cab000057034090200302c115a9c0d0240802c11240067034090200b4c806015c0d024085a40b044007
  | 7, 1, 13 => 0x24081ed0b02c11001c0d0240800811000067034090213602c18001c0903803008111640075c00800c0b0456f001cc1034090200b018057034b30200b04410019c0d0240800c5b02c007034093680b09c00019c0d0240802c3a0180570340900c390781d001c0802c1106467000067034090380302c00425c0d0240800d6e0440070352d038030e811001c0d0240800c0b5b4007
  | 7, 1, 14 => 0x3409020035dc11001c0d0240800c0b5d8057034090200302c115d5c0d5d00800c0b0440070a40800c0b0441919dc0d1400800c0b00005703409020035cc11001c0d0257200c0b04400700009038032681100180d0240817c0b044007035710300302c11001c0d024084a8110000670340900c9a0441d001c0d0210517469044007034090200302c1805dc0d0205d00c0b044007
  | 7, 1, 15 => 0x34090200b0d806015ca20240802c1119c0070340800d7d00811001c0d0257c00c0b0440070340800c0b06406015c090200302c9f19c0073c4090380300811001c0d0204b02c110640075ec090200302c11001c0d0900829c0b0440070357a0200302c11001c090200302c5119c007034080300302c51001d790200302c115e000703409038ae02c11001c0d024080fc0b0443e7
  | 7, 2, 0 => 0x34090200360811001c0d0250700d81044007034090207304400019d80034090200345011703409020020447a019c0900c0b0446d19c007034fc0200b04462001c0910c0802c11000067024080500300811001c0d0240800d7f0440070340800c0b0e419001c0d0240800c0b080057034090382b02c18001c0902003008110017e70000d02408078060158090380302c02044007
  | 7, 2, 1 => 0x620090200302c11081c0d0240800c110783e7034090200b61c11001c0d0254702c11000067034090200302c11089c0d02408078620000570340908c0302c00015c0d1000802c11000067034096180302c11001c0d6140800c0b0440070340802c1129019001c0d024ce00c0b1e80570340800c0b04584001c0d60c0800c0b044007034090200302c1f019c0d0241400c0b0e4007
  | 7, 2, 2 => 0x340908c0302c11001c0d0200302c1122c00706c0800c0b04467001c0800c020441919c0070340900c113901d001c0003c0d0240802c0560340962c030458a001c0d02003078190000570340900c0b0441d0f9d5f0240800c0b62400703409020eb02c06015c0d02408568110001570340951c0325811001c0d0240800c0204490725c0800c0b04419001c0d0208100c0b000057
  | 7, 2, 3 => 0xa4090380300811001c0d0240800c910e4007034090200302c11639c56034090200b0180570340902c111881d001c0d0240842c0b0000570200302c5c04419001c0d020031c40b044007024081ec0302c9f001c0d024080b80b000057034090900802c06015c0d024df02c11634007034090200302c00015c0d024080441e1880070a40d0240800c9a045c0d6300800c0b044007
  | 7, 2, 4 => 0x34090200302d91001c0d020712300b044007034090380b0e462001c290340903803008117034df2480b04419001c0d0240841469044007034081343a1a411001c0d0240800c0b044007034090206102c11001c6f0200302c110640070340949c0302c39001c090380300811060007034090219002c11019c0f034090200b0e4007034090200363c11001c0d0243302c11000067
  | 7, 2, 5 => 0x340949c0302c99001c290340902003044e47034090201107800461c0d0200b064000180570340800c0b04599001c0d0240800d980d80070240800c0b04597081c090200302c11658007034090219502c11019c0d0240800d2c650007034090200b0600005dc0d0240800c0b64c007024970200324411001c296480d0240802c1172740d0240302c1d001c0d3a0090200b018057
  | 7, 2, 6 => 0x34090200b04006015c0f0340902c110740070340800c0b0459d001c090200307867000057034090210504489001c0d0240800c02044487034091f00302c11001c0d02003118110780072500800c0b04467001c09384030081119c007670090200302c11001c0d0259b00c0b0440070340908c0317811001c560240800c02000057034090219a00811001c000240800811080066
  | 7, 2, 7 => 0x34090200b68411001c430200302c11000107034090200302c9f001cff0240802c49188007034090200368011001c090200367c1119c007024e100cd604467001c0d0240800c0b1440070240830c0b04467019c0d020a702c110640070340e00c1107819001c1b0200302c1100020727429034090200302dc290340800c0b044197034090200b67811001c0d0241402c11000067
  | 7, 2, 8 => 0x341b0200302c11001ce6034090200b018057034500200302c39001c0d0240824411000067034096900302c11001c240200302c11080107034430200302c11041c0d020030081900005768c240200302c11001c640240802c11080067034096880302c11221cc10200302c11064207034090200b04462241c0902003008112ac007034090390b02c11001c0d0205d00c0b0e4007
  | 7, 2, 9 => 0x6a8090380302c11001c090200302da94180070a4f10900800c0b045c290240800c0b0446770240800c9604467001c0d0240802c690180570a40d0240800da8045c0d025a70380b044007034090200302c11699c0d0200302c112dc007035a50200302c11001c0d0240812c0b044207024081e40302c11001c0d0240802c190180572740d0240800c02001c0d0247700c0b044007
  | 7, 2, 10 => 0xd0200b064060158090200302c113457e703409020036b011001c0d024034505504444703409020a702c41001c0900ca802c1119c0070000d0240802c1805d80d0240802c1111c0670240800d2c02c49001c0910c0800c0b04410703409020030e844015c0d0240800c0b6ac007034090204b02c11001c0d024080ac0b060177000290240e00c0204580906c0800c0b044207
  | 7, 2, 11 => 0x34090200b0180526dc0d06c0812c0b0440070240800c0200020015c0d0240802c00018057034096b8030441e001c0006c0800c0b0442060240800c7304467001c0d025ad00c30044007034030441e07419001c091bc0800c0b044007034090200b08006015c0d0240800c120440070a40d0240802c39189c290340900c0b044ab7034090200b39462015c0d0f40c00c0b0e4007
  | 7, 2, 12 => 0x340800c0b045b0001c0d0200302c116bc1070a40d0250700c30045c0d0240800c02000057304090200302c11081cb6034b30200302c117
  | 8, 0, 0 => 0x34b30240800c0b0000580340902003044360780081580d0240800c0b0e4008034090200302db5044008034090210500c0204400803409020033580b0440080340800c0b6d01106400803409021b300c0b044008034090200302c113440080240800c0b0c01119c008034090200302c116c8008034090200302c116c4008034090200b04439188008035710240800c0b044008034090900800c0b0e40080340900c0b04462074008
  | 8, 0, 1 => 0x34090200302c00015b8803409020030b80b044008034090200e00c0b044008034090200302c1111400803409020033ac0b044358034090200302c73044008034090202b02c111880080000d0240802c62000057034090210500c6904400803409020031840b04400838c090200302c1119c008034090200302c490c8008034090215a02c11000068034090200302c11000478034096dc0800c0b044008034090200302c116d8008
  | 8, 0, 2 => 0x34090200302c111b4008034e80240800c0b0e4008034090200302c116ec008034090200b044320000680340962c0800c110780080000d0240800c0b39405703409020036e80b0440080000d0240800c11390007034090200302db90440080000d024030441e07400703409020c300c0b0000580340800c0b044390640080340900c0b044360740080340800c0b0e8110c8008034090200302c110800580000d0240800c0b0443e7
  | 8, 0, 3 => 0x34090200b4c8110000680340800c0b044195e0008034090200c00c0b0000583fc090200302c1119c0080352d0240800c3a044008034090200302c46044008034080ac0302c11064008034b30240800c0b04400800029034090200302c3970000d0200302c1900005703409020034b00b0440080340937c0800c0b0000580240800c0b0441d19c00803409021bc00c0b04400803409020032300b04400803409020030dc0b044008
  | 8, 0, 4 => 0x34090200300811060008034090200302c2700005839809020030fc0b044008034090200302c11001b8803409020033ac11078008034090200302dc0044008034090200302dbf0440083980d0240e00c0b04400803409020036f80b0440080a40d0240800c020440080a40d0240800c0b044328034096f40800c0b0440080000d0240802c11188007034b3024080b80b044008034090200302c9a0440080240800c0b04467000448
  | 8, 0, 5 => 0x3409021c500c0b0440087100d0240800c0b044008034090200302d8104400838c090200e00c0b044008034090200302c116bc008034090380302c11064008025070200302c1119c0083040d0240802c1100006870c0d0240800c0b044008034090200302c11224008034090200302ce50e4008034090200302dc20440080000d0240800c0b07c0070340800c0b0441970400803409020c300c0b044008034090200302c1120c008
  | 8, 0, 6 => 0x3040d0240800c0b148008034090380302c1119c0080a40d0240800c0b0e8118034090200b394112900080009d034090200302c007034093680802c11188008034090900800c11078008034090200c00c0b044008034093380800c0b0e4008034090200302c000800580000d0200302c11064007034090200b04462000068035c70240800c0b0440080340902003045c60780080340937c0800c0b0440080340900ceb02c11074008
  | 8, 0, 7 => 0x34da0200302c11064008034090200b044360000680340800c0b04419000068034090200302c11000228034090200302c6a044008034090380302c69044008034090200302c111e000803409020037240b044008034090200302c1109c008034090200302c11000b18034090380302c02044008034090200302c117200080240800c3f02c1119c0080a4c1034090200302c1183c4090900800c0b044008034090200302c115d8008
  | 8, 0, 8 => 0xd0240b0441d000067034090200302c390010980a40d0240800c0b04436803409020037340b0440080352d0240800c0b0e4008034090200302c110d0008034097300800c0b044008034090200302c11001cb8364090200302c1119c0083fc0d0240800c0b044478034090204d02c69044008034090200302c11000208034090200302c117280080000d024080441e0000671580d0240302c1107400803409020034500b114008
  | 8, 0, 9 => 0x34090200302c114740080000d0240800c91044007035d20240800c110780080343d0240800c0b000058034090200b0440001863802408038030fc0b0440087440d0240800c0b04400803409020037400b0440080340937c0800c0b484008034e80240302c11074008034240200302c110c80080340902003008110c8008034090200302c1173c008034093380302c110007a8034090200302c117380080002903409020030441e7
  | 8, 0, 10 => 0x35d70240800c020440080a40d0240800ceb02c11803409020030083a044008035d60240800c0b0440080340900c0b39411074008034090200302dd5044008034b30240e00c0b0440080a40d750090200302c1180000d0252700c0b0440070000f034090200b0440070240800c0b0443919c008034093380800c11078008034090200302c1174c0083c40d0240802c11188008034090200b044491880080000d0240800d22044007
  | 8, 0, 11 => 0x3409038c300c0b0440086200d0240800c0b0440083c40d0200302c11064008034090200302c001e8058035d90240800c0b0440080340800c0b04449064008024080ac0302c1119c008000090200302c67000057034093380302c1107400803409020037600b044008034090205d00c0b044008034090200300811188008034090900802c11000068034e80200302c110c80080000d4b40800c3a0440070000d0200302c46044007
  | 8, 0, 12 => 0xa456034090200302c11803409020032480b044008034090210502c11188008034090200302c393740080000d0240800d140444470340937c0e00c0b044008034090380302d810440080a40d024240200302c118034097740800c0b044008035dc0240800c0b04400876c29034090200302c11803c0d0240802c110000681580d0240802c11000068035da0240800c0b0440080343d0240800c0b0440080240800c0b04467418008
  | 8, 0, 13 => 0xa40d025e00200302c1180000d024080ac0b06000700029034090200b044067034090200302c39064008034090200302c1177c008034090200302c110007a80352d0240302c11074008034090202500c0b044008034e80240802c11000068000f10900800c0b0440077780d0240800c0b044008000090200302c1119c0070000902003008111240070340902003008110d8008034090380302c1100005803409020034500b044008
  | 8, 0, 14 => 0x34090200302c690e40080a40d0240802c11188008034090200302de2044008024da0200302c1119c008034090200302c00110058034090200302c020e4008034090380302c110d00080240800c0b044670000683fc0d0240800c0b0000580a40d0240800cc902c118034090200302c117840080a40d3a0090200302c118034090200302c3919c008000000240e00c02044006034090200302c3004400827429034090200302c118
  | 8, 0, 15 => 0x27429034090200302c00803409020030fc0b000058034097980800c0b044008034090900800c020440080a40d0200302c1106400803409020037940b044008034090200302d22044008034090200302c110740083980d0240800c0b2640080340937c082480b0440080000d0240800ceb0d8007034090200302c11790008034f90240800c0b0440080340941c0800c0b000058034090200302c11001e38034090200b04418188008
  | 8, 1, 0 => 0x3409020037ac0b0440083980d0240302c11074008034090200302c117a80080343d0240800c0b144008034090200302c11001e980340941c0800c0b04400800009020030dc0b044007034090200e00c0b0e400803409020031c40b0440087a00d0240800c0b0440081580d0240800c02044008034090200302c1165c008034090211c02c11188008034090200302c114b80080340800c0b0441806400803409020030441e79c008
  | 8, 1, 1 => 0x90380302c02044007034090380302c110007a80340900c0b00811074008034090200b0443218800803409020031a41107800803409038034500b0440083c4090200302c1119c0080a40d0240800c0b044108034e80240800c02044008034b30240800c0b0e4008034090200b0446246c008035ed0240800c0b044008034090200302dec0440080343d0240e00c0b0440080000d0205d00c0b0440070000d0240800811000067
  | 8, 1, 2 => 0x34da1400800c0b044008034df3f00800c0b0440083c40d0240800c0b104008034090214200c0b044008034093bc0e00c0b0440080000d0240800c0b044227034090202b00c0b000058034090200302db40440083040d0240802c111880080340800c0b04432064008034090380302c30044008034090200c00c0b0e40080000d0200302c390640070000d0240800c0b0800577b80d0240800c0b044008034090200302c114ec008
  | 8, 1, 3 => 0x34090200302c115880080a4090200302c1119c008034090200302c115e00080000d0240800c0b0000570000d024080441e1880070000d0242300c0b0440070a4e6034090200302c118034240200302c110001081900d0240802c110000683fc0d0240e00c0b0440083040d0200302c11064008034090200302c3900020803409020036e411078008034090200302c110009e8034090200b04400018858034090200302c11018058
  | 8, 1, 4 => 0x34c80240800c0b044008034090211402c540440080a40d0240800c0b1a41180000d02408414690440070000d0240800c0b0440070000d024081840b0440070340800c0b04436064008034090200302c117040080340900c0b0c01109c0080700d0240800c0b0440080000d0240b044620740070000d020031c40b0440070240800c0b0441819c0087bc0d0240800c0b0440080a40d0240800c0b0441983000d0240800c0b044008
  | 8, 1, 5 => 0x340906c0800c0b044008034240200302c11064008034097cc0800c0b044008034090200302c117c8008034090200302c390007a8034080300302c110c80083c40d0240800c0b044228034090200302c115bc0080340800ceb02c11064008034097c40800c0b044008034090200e02c11000068034093680800c0b044008034090200302c1131c008034090200302c11000d0803409020037c00b044008034090300302c11074008
  | 8, 1, 6 => 0x340900c0b0c0110007a8034090200302c39000448034091bc0800c0b04400803409021f800c0b044008000290340800c0b04419703409021f700c0b04400871029034090200302c118034e80200302c11064008034090200302c117d80087d40d0240800c0b0440080340900c4d02c11074008034097d00800c0b044008034090200b0441e188008034090200302c111640081580d0200302c11064008034090200302c300e4008
  | 8, 1, 7 => 0xa40d0240800c0b0440080000d06c0800c0b0440070340941c0302c300440087e40d0240800c0b0440080340900c0b0441d0007a8034ce0200302c110640080a40d0240800c0b0442080340941c0800c0b0e40080000d0240800c0b27c00754c0d0240800c0b044008034090210500c0b0000580000d0240800c0b144007034090200302d2e0e40080a40d0240800c0b0440580009d0a40d0240800c0b73980d1000800c0b044008
  | 8, 1, 8 => 0x3040d0240800c0b0440080340800c0b1a4110640085e40d0200302c11064008035fd0240800c0b044008034090200302d44044008034090200302c62000058035fc0240800c0b044008034090200b0441d000068034b30200302c110001080000d0240812c0b044007000290240800c0b044677034090200302c110017e8304090200302c110002087ec29034090200302c118025071bc0800c0b0440080340900c0b0441d001fa8
  | 8, 1, 9 => 0xd0240800c020000572cc090200302c1119c008034090200302c39804008000c10240800c0b044207034090200302c116340083040d06c0800c0b044008035a30240800c0b044008034090200302e000440080340800c0b044190002087fc0d0240800c0b044008034090900800c0b04400876c0d0240800c0b0440080000d0240802c00018057000091bc0800c0b044007024240200302c11000208034090200302c11001fe8
  | 8, 1, 10 => 0x34090200302c11064008
  | 9, 0, 0 => 0x34090200302c11074008034090200302c30044008034090200302c110007a8000090200302c1119c00703409020034500b04400803409020032480b0440080343d0240800c0b044008034090200302c11000208034090200302c1109c008034090200c00c0b0440080000d0200302c110640070340937c0800c0b04400803409020c300c0b0440080000d0240802c11188007034b30240800c0b044008034090200e00c0b044008
  | 9, 0, 1 => 0x34090200302c11064008034090900800c0b0440083040d0240800c0b0440080a40d0240800c0b044008034093680800c0b0440080000d0240800c0b0440070000d0240800c0b0000570340941c0800c0b044008
  | 10, 0, 0 => 0xd0240800c0b044007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 54
  | 6 => 64
  | 7 => 74
  | 8 => 84
  | 9 => 84
  | 10 => 74
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3c38380000000f7eec033030f0e0e7cf0000000003303b46c7bf400000003c00000000000fc000000cc0c3c3839f3f8f9f0fcc0f0e0e00000003dfbb0003300006c60036cd9d36fffffffffffff00000000
  | 0, 1 => 0x33f3c3c7c60c3ffffffffc03f00000000fc07fc00ffffffc000003fffffc03c00000ff0000fc0000fc03c383b735cb80f7eefb80cc0001b1ef000000000fff0003ffe003ffe003ffc03f00ff07f0fc07fcfc
  | 0, 2 => 0xcf3c3f7effffc000000033f0000fcf00003d800ee0000003031c3800000003c03f00dc0720fc07fcecf00fc00000003f00000000f0e0e00000003d8000003303b46c7bf76cd9db6fffc000fff80000000000
  | 0, 3 => 0x3303b46c7bf70c990b4ff0f1f12328d1fc2044110ff03fc03e03c0fe00c0c000000fffffffffffffffff0003ffe003ffe000000000e0c0c7cf00000000000fffc001ffc001ffc000000e00006cdc32642d3
  | 0, 4 => 0x6c1bc36019d3600f0e0edc000003dfbbecf00fc03fc1fc3f01ff003ffc000000000fff80000f00fc03fc0003f01ff3f3fffffffff80000000000fff0003ffe0000f600003ffffff00000000000000
  | 0, 5 => 0xf00fc03fc1fc3f00003f33030f0e0e7cfe3e000f30c33bc770bc84009ee3b7f33f12e4e102ffffffffcf3c3f7efffffefdfdfeff33f12e4e1023cd9bd2c0000000000003ffffffffccc0001b1800ff3000db
  | 0, 6 => 0x3f3bbc0000036ffffc000c000c18162c031632ca03f3bbf7f7ffc00000000000000000000d8067400f000003fc1bc3f019d3f00cc0001b1800db3000db03c38380000036f7ffc00000e00dc07200007b8ec
  | 0, 7 => 0xcc0c3c00000038f9f0c03ffffffe0e7cf00000000ffffc03ffffc3fffff3fc000000ffffff0007ffffcc00003839c3b8f9e0fcc0f0000dcd00003d800eefccfc4b93840893262493f0f1f1dcd72efc2044ee
  | 0, 8 => 0xffffffc6c7bf400000003ffc000fff80003d800ee03303b46c7bf40c58cb280f0e0edcd72e00000000ffffffc000003ffe000000cc0ed1b1efd0330020303303b46c60036cd9db6fffc000e0e000fff800f3
  | 0, 9 => 0xfc3fffc8ca3c7f081f044f00ff01fe03f1fe03f0fcc000038380038f8003cc0f0000c0c70e03df83e2cc0c3c3839f3f8f9f0c03c03f000000000007b80003303b40000036cd9d8000fceef1b1efd00000000
  | 0, 10 => 0x6c1bc000000003ffffffdcd72effffffeef00fc03fc1fc0001ee3b33030f0e0e7cf03c783e203c383b735cb80f7eec000cc0ed1b1efddb36760003300006c7bc36cd9d36fccc000ff1800ff3000ff
  | 0, 11 => 0x380001b370f9f0f4c0f0e0edcd00003dfbbeecfc0003f3c0038fe003ffffffff00000003dfbb0003f03b46c7bf76ff9db6c0cc0ed1b1efd00000000fc3c7c7fffffff08113ffccffedff1ffdfc07fcfc
  | 0, 12 => 0x3fffffc000003ffffc0edfffefdfff800ff03300006c600000000003ffffffe0e7cfffffff00cc0c3c000000000000000cfcf0f1f18301c183c0ccc0c3c0001b378f9f0f4fc03f0000f80ffc07fc03
  | 0, 13 => 0xf3cfc38000003ff7ffc03cf3f0e00000003dfbb000ff03fc0000000fe00c033030f0e0e7cfe00000f0fffc3c0000003ffff0c000f0e0ec0c70e03dfbbe20000003031c380f1e0f8bffc000e0e000fff80000
  | 0, 14 => 0xf00fc03ff1ffbf01ff3f0000000df06f0d80674fcfc00003838003ff8003cfccffede4190d27318a2703c0003735c380f7e0fbbffffff000000fc00000003f00037f60036fe003ffc03f00000000fc07fcfc
  | 0, 15 => 0xc00c003801f0000000003f0ce0e232f2efc27bb11f00fc00000003f01ff003c03f00dc0720fc07fc00ffffffc000003f01ff003c03f00ff07f000000000fc0ffc0000003f01ff003ffff1ffff9323cd9bd2c
  | 1, 0 => 0xfff0003ffe000001ffc000f0000dcd70e03d800eecc00003838000000000000f0e0e18162c03dfbb00fc3fffc8cbffff09ffc443300121be6f2d8ce75d8fff0003ffe003f00003f3f03ff0ffe7fffc07fcfc
  | 1, 1 => 0xcc00003839c3800000003c03f001b06f0fc07fc00fffffff735cb8000000000000e0c0c7cfc3e7c3f3303fffc0c3ffc701ffc00cfcf0fe0e7cf1c183cf3ffffffcfce3c7f0e1f077c03f0000000000000000
  | 1, 2 => 0xfc0ffc0000003ff9ffc000f0e0e18162c03dfbbcaf000000000003f019d003ffc0001b1800fff800db03c383b735cb8000003b3003000e007c0e007c0f00003803731cb80f1eefbbf03ff0ffe7ff00000000
  | 1, 3 => 0x3303b46c7bf76019d363ffffffff07f00000000003303b46c7bf7ffffffff3030f01f1830e3e7c30c0000380001b34000000000f0e0edc072003dfbbec03303b4001b376cd9db4c0fc000dfd80003d800ee
  | 1, 4 => 0xcc0c3c38380038f9f0fcc000000ffffffffffff00c3fc03f807f03807f03c33030f0e0e7cfc32642d3cc0c3c3839f3f001903433030f0e0e7cfffffffff0000383031f3f0c990b4fc00000ff06f0fc0000fc
  | 1, 5 => 0xf00fc00601883f01ff3233030f0e0e7cfe007c000000ffffffe000001ffffc0cc0ed1b1efdd80674000ff03fffffffc0fe00fff3030f0e0e7cfe0204011f000003fc0003fc8003fc000e00df07f0d807fcfc
  | 1, 6 => 0xfffc001ffc001ffffc003fff0007ffffffffffcf3c077efe4c8e346d4a3ffffffe0e00000000000fffffffffffffffe003fc0f0e0edc07200007b8ecf3cfc3bff5ff8000000000f31f1dcd0d103d844ee
  | 1, 7 => 0x3303b76f7fff6fdfdfefffffff1b1efddb3676dbfccfc4b939ffc932624933030f0e0e7cfffe7ffff0333bb77c7ff76cdffbfcc30f02040000ffffffffffffffc000000000003fc0cc0001b1ef0db3000db
  | 1, 8 => 0xff000003e0000fe0000fffc0ed1b1efdfffe76dbffffffc000000001ee0000f0e0edcd72e031632cafffffffffffff8f9f0fcc0cc0ed1b1e2cdb3676dbffffffffffffffffffc003fc0ff00f80fffffffff
  | 1, 9 => 0x3c383b7358b00f7eefbbfffffffffffffc07fcfc03c383b735cb80f7ee3b8000000e4e102fffffffff00fc03900403f01ff093fff1ff20f80f27f8030300000000000038f9f0fcfffc0fffff80ffff803ff
  | 1, 10 => 0x33f3c3c7c60c0f366f4b00f0e0effffff03dfbbffffffffc0000038f9f0c000f0e0edcd72e03d80000f00fc03fc1fc0001ee000cfcf0f1f183018103408ffffffffffffc000003fc0cc0ed00000000000000
  | 1, 11 => 0xfc0ffc3ff9fffff9fffffff3f1efcf72e27dfbbee00c380b130408032624900c0e0cdcd72e03d7bbeefffc3c3ffff3fffe003ffccffedff1ffdff37fefffffc3c3ffff3fffff0ffff0f1f12328d1fff84713
  | 1, 12 => 0x3303b47c7bf76cd9db7fffffffe0e7cffffffff3fffffffffffff6cd9db6ff0f1f1000000fc204400ffffffffc1fc3fffffff3ffffff000000ffffff00f00fc03fffffff01ff3fc0000000007ffffffffff
  | 1, 13 => 0xfc0ffc3839f3fff9fffcf3f3efefcf7ef00000000fc3c7c48ca003f0811047ffffff002801ffffff0103f3bbf7f7fff6fffffffffffff1b1efdffffff0003303b46c7bf76cc0036fffc0edfffefdfffe76ff
  | 1, 14 => 0x3c383bfffcb80f7eefffcf3f0e000000fc07fc00f00fc03fc0003f00003f00f0e0edcd72e03dfbbff03303b46c7bf40c40032bf03ff0ff07f0ffe7fffcfffffffffe003fffffffff00000ffe000fc0000fc
  | 1, 15 => 0xffffffc6c7bf7ffffff6c0f0e0edfdfff03dfbbfffff03b4000003fff9d803f00000ffe000ffe000ff0000003ff5ff8000003f8000e00dc0720d807fcecffffc03ffe003fffff3fff03f10e4e10224c18924
  | 2, 0 => 0xf3cfc3bff5ffbff7ffff80000001b1efd000000dbcfcfbfbf3dfbf8fffeffc0cc0ed1b1ef0db3676dbcc0c3c3839f3f8f990bcff0f1f12328d1fc2044ffc00c000000003801f0003cf3f0edcd72effdfffee
  | 2, 1 => 0xfffffffffffff0c990b4c0f3fffdcd7ff03dfffee0003838001cb8001eec00cfcf0f1f18301c183c00cc0c3c3839f3f801f03c3ffffffffffff03d800eefccfc4b938408000000033f30f0fcf7cfe3ffc3ff
  | 2, 2 => 0xffffc03ffffc000000003fffffffffffffff80000ffffc38000003fffffc03ffffffffffff03dfbbeecfffbfc000003effffc000000e00006cddb2676d3fffffff838003ffffffcc0cc0ed1b1efddbf7f7db
  | 2, 3 => 0xfffc3c3ffff3c000000003fffff00ffff03ffff03ffffffffffffc0fe00c0ccfcf0fdfdf3e1fdfbfee03c38387040800060e030cfcf0f1f1830fc387c1dcc0c3c3839f3f8f9f0fcccfcf0f1f183000000000
  | 2, 4 => 0xf00fc03801f03f01ff3c00cc0ed1b1efd031632000000000000003ffffffcf3030f00006cd00000000ffffffc6c6000000000000f0e0edcd72e03d800ee00003806c1bf76c99db6fffffffffffcf00000000
  | 2, 5 => 0xfffffffffffff8f8003cfffffffffffff24c98924fff383bfffcbbfffeeffc0fceef1b1efddbffffdbfff0003efe003ffe003ec0f0e0edcd72e0007b8ecf00fc03fc7ff7f01ff3ffc03f00fffff0fc07fcff
  | 2, 6 => 0xfc0fffc809ffc901ffc033cf0fd000000fbf7f70003f003ffffffc006003ffc03f000007f0fc07fc0003303b46c7bf40000036f3cf0fdfbffffdb3676dbf33fc03fc7fc3fcdff3ffccc000ff1800fc0000fc
  | 2, 7 => 0x38006c1bc3601ff363ffc000fff800fc00000003c383b001c000f7eef800cc0ed1b1efdfbf7f7fb30c3c0810000010202013c03f00000000ffc7ff0003303b46c7bf7608110440cc0ed1b1efdffffffdb
  | 2, 8 => 0xf00fc006c1bc3f01ff363fff1ff23f8dffff84713fff0003ffe003ff8003ffffffffffffff0007b8ec03c383bf3dcb80f7eefbbfffffffffffffc0000fcfc3c3c08ca307f08100473030f0c0c7cfe3e7c3f3
  | 2, 9 => 0xfe00c0ffffffffbffff0000000003c3803735cb80f7eefbbffffff202000ffffff0003303b4001b370c990b4ff0311020200024000000fccfc4b838408932624803fc0ff00ffff03f80303
  | 2, 10 => 0xfc0fc03ff9fc3ff9ff3fc003f1200010200018900ffffffffffffc7060f0333030f0e0e7cffbf7f7fbffffffc6058b3ffffff2bffc0edfff800fffe76ff03c383b735cb80f7eef880f0e0edcd72e0007b800
  | 2, 11 => 0xfffffff93840bfffffc93c00000ff0000fc0674fc000ffb4001ff4001ff8000cc0ed1b1efd0006760000000006c1bc36c99d36f3f3efefcf7ef03dfbbeefccfc4b938408900620900cc000df1800db3000ff
  | 2, 12 => 0xfff0003fc6003ffe003fc000000ffffff000000fff00fc03fc1ffff01ff3f3fff0fd000000fffff70033f3c3c7c60007060f030c0c1010308101c000400f00c003fc1fc3f01fd3f00f0e0edcd72e03dfffee
  | 2, 13 => 0x3ffe000000003fc0f0e0edcd70e03dfbbee03303b46c7bf76ff9df6fffc000fff830fff800ff03303b46c7bf46040d0233ffeffffffff00000000fc0c7c3839f3f9f9f0fcc3fc0ff1ff83f03f8030f
  | 2, 14 => 0x3c383b73fcbc0f7eefbc00000000000024c98924ffffffffc7ff400000003ffc000fff800fff800db03c3c3f735cf80f7effbbc03f001f0030fc07fc0cfff0003fffbc3fff9d3ffffc000fffffffff800ff
  | 2, 15 => 0x3c383b735cb80c5eebb8000000ffffff0000000003f00006c60036fe0036fc03f001b0000fc07fcd8fffffc0000003fffffc03fff110fff800fff800ffffffffc001ffffffffc00003fff0000000007ff00
  | 3, 0 => 0x383031f3c0f1e0f8bc03f00fc07e0fc07fcfcfff0000000003ffe0034c003fff0007fffc27ff11f3f0003ff6003ffe003fc0f0e0edcd72e03dfbbca0003800000000001ee003f0f1f12328d1ffffffff
  | 3, 1 => 0x38000000000f1eec03ffffffdfdfff000000003ff3ffc7fe0fc7fe0fc3fffc012fff802fff801fffc3ffc7fcbfc7f09ff3f7c031002300d0fc004410fccfc4800000093262403fffffffff800ffffff00
  | 3, 2 => 0x3fc000000ffe7ff000000fffffffffffffff8f9f0c000c000c0000000316320003303b46c7bf76cc000033030f0e0e7cffffffff3fccfc4b938408032624933cf0fdfbffffe3e7c3f3
  | 3, 3 => 0x3c383bf3dfbc0f7eefff3030f0e0e7cf000780e0000ffc0001ffc001ffc03ffffff000000fffe7600f00fc03700003f01ff3b3300000e0e000e3e783f3000fffc001ffc001ff0000fceefdfdfff03dfbbee
  | 3, 4 => 0xfc0c3c3839f3fff9f0fcfffffffffffff0000000cfff0003ffe003ffe003ffc03f00df07f0fc07fcfcfffffffffe003ffe003fffffffffffffffc07fc00cc00003839c380f1e0f880f0e0edcd72e03dfbbec
  | 3, 5 => 0x1ffc03c03f002300d0fc07fc10f3cfc3bff5ffbf01ff3f00f0e0ed8d72e03dfbbeafccffff93843c93262c93ffffff1b06f0ffffffd803303b7ffffff6cd9dbfc0f0e0e00000003dfbbee
  | 3, 6 => 0xf3303b7fc7bf7fcd9dbfc0031f10000d10000440003c00000000000f6000000cffff1b1fffdb37ffdbcf3c3f46c7bf7efdfdf6c0000000006c0c00640d003303b40060340cc0080c003fff0007ff0007ff00
  | 3, 7 => 0x33f3fbc7c7bf77cf9fb7c0fce0edfdf2edbffbbffffcfffbffdfffffffffff0f3e0efcd7eee3dffbfe0000003735cb8000003b80f0e0edfd7fedbdffffeff3c7f4ecfbf7fcd9db6c0c000c18162c00000000
  | 3, 8 => 0xffffc3bfffffbfffffffffffffffffffffc204411cfcfbfbf3dfbf8f9f0fcc0f0e0edcd72efffffffffffffff7f7ffffffffffc00000000000003dfbbee00003b4001bf40019d803ffffffffffff03dfbb00
  | 3, 9 => 0x33f3c3c0000007060f0000fc00f00180000180000cc0c3c3031c3b8f9f0f8bcf3f0eff07f0ffdffffcf33ffb7fc7ff400000003ffffffffffff0007ff00cc000000000038f8000000000001f18300000000c
  | 3, 10 => 0xfff383bffe003fffeeffffff000ffffc0ffffc0ffffffffffffffc0f1e0f88000000000000ffffff0003303b46058b36cd9db2bfff1f1fff8d1fff844ffffffffffc0003fffffff3ffffffdcd72e03dfbbee
  | 3, 11 => 0x3300346c60c06040d023ffffffdcd72effffff00f3c383bff5cbbff7eeffbffffedfffffdfffffefffff0003ffe003fffffffffffffffffffffffe76fffff383b735cbbfffeefbbffce0effff2e03dfbbee
  | 3, 12 => 0xfc300008ca003f0800047ffc000ff0000fff800fcc00c003831f3b8f1f0fc8c00f001f00301c003c0cfff383bfffcb800000000000000dc0000000000ec03003b0605bb70cd9cb6c000000000000fff800ff
  | 3, 13 => 0xffffffffffbf7fffffffffffffffffffffffffffcfff383bfffcbbffe003fc0fceefdfdfffdb3676dbcc0c003839f038f9f03cc0c0000181000031000cafff03b7fffbf400000003ffffffffd7fefffffffe
  | 3, 14 => 0xcc0fbc3f39fbf8f9feffc003fffffffff0007fffffffffffefffffffffffefffffffffffffff37fefffccfc4bff9fcbf33ff7f00000e0000000c3264200f33ffb46c7bf7fcdffb6f3000e0e0e6cde3e642f3
  | 3, 15 => 0xfffffffffffffffffffffffc00000000000000000fff0383fffb37fff90bfffffff0ffffffffffffffffffffc000003fffffffc3fc0ff00f80f00000000fffffff701c83ffffffb33cc000fbf800fbf000fb
  | 4, 0 => 0xcc0c04383840883060480000000c0c00003c000e2
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfbefdfe5a16ebff7ffdb33574f6e9ffcf82a543935734fb5edfbf648919a4fca8800960000fd5a986ccd5d3dba7ff3f8f9f0fceaf2e3e94852a6fdfbb6c5734f25edfbd76cd9d36fffffffffffff92a56793
  | 0, 1 => 0x32a2c245800c1f56af1b3cabf499605b0fd5ffc6cffffffe5a16ebfffffdb3ca8800ff0240fd5a98fcabcb8fb735cb9bf7eefb95cd3c97b7ef592246493fff2203ffe917ffea63ffcabf49ff07f0fd5ffcfc
  | 0, 2 => 0xdf7dfffeffffe4a959e4fbf4880fdfa45effa98ff89490db235c380a140e0bcabf49de07b0fd5ffcecf2afd265816c3f57ff1b2af2e3e94852a6fdfbb6c5734fb5edfbf76cd9db6fffc880fffa4592a00093
  | 0, 3 => 0x5734fb5edfbf74c999b4d50d1c12328d1902044110d502d803e03c0a800c0c000000697a456d5a98fffff2203ffe917ffea63ff3574f6e9ffcf82a54393000ddfc0016e800159c011450e4697ecdc32642d3
  | 0, 4 => 0x5224d25ec1bc36459d362af2e3edc872a6fdfbbecf2afd27fc1fc3f57ff3f3ffc880968000fffa986cf2afd27fc1fc3f57ff3f3ffffffffffff92a56793fff2203ffe917ffea63ffffffff9685ba92a56700
  | 0, 5 => 0xf2afd27fc1fc3f57ff3f33574f6e9ffcfe3e7c3f3a69ba2370bc85b5fee3b6a32c128481026ddb996cdf7dfffefffffefdfdfeea32c128481022cd9992c0000000000001b56a61b3dec880ff7a45ff7a98ff
  | 0, 6 => 0xffffffe5a16ebfffffdb00c022c58562c4b1632caffffffffffffe4a959e4d4893491204b0d9167448f2a6d27fc1bc3f57bf3f15cc0807b7a45db3210dbfbefdfe5a16ebff7ffdb28a2e08dc07206d5fb8ec
  | 0, 7 => 0xcd5d3da02162b8f9f0d83ffffffffffff92a56793fffff27ffffd7fffff3fc000000697a4500000093cd592dba7fd3f8f9e0fceaf0800dcd2046fda98eea8cb04a1204089326249150d1c14a529490204482
  | 0, 8 => 0xffffffffffffe4a959e4fffc880fffa45fffa98ff5734fb5edfbf76cd9db6eaf2e3edcd72e02852382ffffffe5a16ebfffffdb15cd3ed7b7efd922466935734fb5edfbf76cd9db6fffc880fffa45fffa98ff
  | 0, 9 => 0x5434f248ca3c640819044ffcbbf16f83f1eb83f0fcd50203a7e9178f8a03ceaf2c36dcd70e6fdf9beecd5d3dba7ff3f8f9f0fcfcabf499605b0fd5ffc6c5734fb44812e36cd9d923ffffffffffff92a56793
  | 0, 10 => 0x5224d25ec1bc240119243ffffffded7beffffffeef2afd27fc1fc3f57ff3f33574f6e9ffcfe3e7c3f3abcb8fb735cb9bf7eefb95cd3ed7b7efddb3676db5734f25edfbd76cd9d36fdec880ff7a45ff7a98ff
  | 0, 11 => 0xcd5d3dba7ff3f8f9f0fceaf2e3edcd72e6fdfbbeeefd2203f7e917bfea63ffffffff9685baffffff6cfff6fb7fffbf7fffbfbff7df7fffbffff92a567935434705adeb564081124fdeffedff7ffdff7ffeff
  | 0, 12 => 0x1a5e9140000024fffdbedfffefdfffefeff5730201ede9164880024fffffffffffffffffffffcd5d3da02162a0a950c00ca8b091600301c183c0ccd5d3dba7ff3f8f9f0fcfcabf49967db5fd5ffc6f
  | 0, 13 => 0xfbefdfe5a16ebff7ffdb3efbf7f9685baffdfff6c0d502d80200280a800c033574f6e9ffcfe3e7c3f3ffff3da5a162bffff6db2af2e3edcd72e6fdfbbee89490db235c398f1e0f8bffc880fffa45fffa98ff
  | 0, 14 => 0xfbefdffff5ffbff7ffffbca9b49ff06f0fd5efcfcfff2203ffe917ffea63fe966ca484790d26698a27abcb0db735c39bf7e6fbbffffff9685baffffff6cfff2203ffe917ffea63ffcabf499605b0fd5ffc6c
  | 0, 15 => 0xc00d103a41f020015024150e6be232d6b90252311fbefdfe5a16ebff7ffdb3cabf49de07b0fd5ffcecffffffe5a16ebfffffdb3cabf49ff07f090056490ffffffe5a16ebfffffdb2ebaf1b9681323cd9bd2c
  | 1, 0 => 0xfff2203ffe9164a80024eaf2c36dcd70e6fdf9beecd50203a7e9160a80024eaf2e3edcd72e6fdfbbee543dffc8cb7ee40959c4569935b7b86f2d99675d8fff2203ffe917ffea63ffffffffffffffffffffff
  | 1, 1 => 0xcd592dba7fd3e0a940e4fcabf49ff07f0fd5ffcfcfffffff7b5efa4a959e0b3574f6e9ffcfe3e7c3f3102ddfc0816e840159c00ca8b097f7a751c183c9f76b6f24dca3c670e1f077cabf499605b090056400
  | 1, 2 => 0xffffffe5a16ebfffffdb2af2e3edcd72e6fdfbbeef2a6d265812c3f57bf1b3ffc880fffa45fffa98ffabcb8fb735cb9bf7eefbb003440e907c0e147c0f0abcb8fb735cb9bf7eefbbffffffffffff92a56793
  | 1, 3 => 0x5734fb5edfbf76cd9db6fffffffff87fa92a567905734fb5edfbf7fdfbfbff3574f680858ae3e7c3604514391a5fb3608910a4eaf2e3edc872a6fdfbbec5734fb5edfbf76cd9db6fffc880fffa45fffa98ff
  | 1, 4 => 0xcd5d3dba7ff3f8f9f0fcc000000697a456d5a98ffc00d103a41f03851f03c33574f6e9ffcfc3a743d3cd5d3dba7ff3f0e9d0f4f3574f6e9ffcfefffdbffcd5d3dba7ff3f0e9d0f4fca9b49ff06f0fd5efcfc
  | 1, 5 => 0xf2afd27781ec3f57ff3b33574f6e9ffcfe3e7c3f3000ddfda5fffc00159e4d5cd3ed7b7efddb3676db0d502d9a7e93c0a800e4f3574f6e9ffcf82a54393f7b2203fde917fdea63ffcabf49ff07f0fd5ffcfc
  | 1, 6 => 0xddfc0016e800159c0000377f0005ba6d5fff6c9a69c6e4a04c8e346d4a3ffffffffffff92a56793ffffffffffffffffffffeaf2e3edc872a6fdfbbecfbefdffff5ffa4a159e4aaf1941dcd2946fdadcee
  | 1, 7 => 0xdf7dfffefffffefdfdfefffffffffffffdbb777dba8cb04a120408932624933574f6e9ffcfefffdbfff7bffb7fdfff7fdfffbfc8208000400006d5a986cffffffe5a16ea4a959c015cd3c97b7ef5db3674db
  | 1, 8 => 0xd5020003e0140a80000fffdbedfffefdfffefeffffffffe5a16ebfffffdb2af2e3edcd72e4b9733cafffffffffffffcf9f9fcd5cd3ed7b7efddb3676dbffffffffffffffffffffc3540b600f80f6ffa9b6f
  | 1, 9 => 0xabcb8fb735cb9bf7eefbbffffffffffffffffffffabcb8fb735cb9bf7eefb80000000000006d5a986cf2afd265816c3f57ff1b03540b600f80f02a003030000000000001850a0183ffc8b6fffa4ffffa9bff
  | 1, 10 => 0x32a2c245800c0f162f0b2af2e3efdff6f6fdfbbffffffffe5a16ebcf9f9d82af2e3edcd72e6fdfbbeef2afd27fc1fc3f57ff3f0ca8b0916003018103408ffffffffffffe4a959e4d5cd3ed1204b892246600
  | 1, 11 => 0xffffffffffffffffffffeaf2e3edcd72e6fdfbbeea8cb04a12040893262492af2e3edcd72e6fdfbbeeffff3dbffff3fffff6fffdeffedff7ffdff7ffeffffff3dbffff3fffff6ffd50d1c12328d190204411
  | 1, 12 => 0x5734fb5edfbf76cd9db6ffffffffffffffffffffffffffffffffff6edddf6d50d1c102009090204400ffffffffe1febfffffff3ffffff9685baffffff6cf2afd27fdffd7f57ff3fc0000000000006d5a986c
  | 1, 13 => 0xfffffffffffffffffffffbf7efefdffef82a5639354347048ca34640811047ffffff96adbbffffff6dfffffffffffffffffffffffffffffffffffffffff5734fb5edfbf76cd9db6fffdbedfffefdfffefeff
  | 1, 14 => 0xabcb8fbf7fdbdbf7eefffefbf7f9685baffdfff6cf2afd27fc1fc3f57ff3f2af2e3edcd72e6fdfbbee5734fb5edfbf76cd9db6fffffffff87fafffffffcfffffffffffffffffffffffc880fffa45fffa98ff
  | 1, 15 => 0xffffffffffffffffffffeaf2e3efdff6f6fdfbbfffff6fb65a12e3fffbf9b3ffc880fffa45fffa98ff0000001a549100000024bcabf49de07b0fd5ffcecfffff27ffffd7fffff3fea32c1284810224c98924
  | 2, 0 => 0xfbefdffff5ffbff7ffff8000000697a4500000093efdfbfbf7ffbfbfffeffd5cd3ed7b7efddb3676dbcd5d3dba7ff3f8f9f0fcd50d1c12328d190204411c00d102001603851f0183efbf7fded7beffdfffee
  | 2, 1 => 0xfffffffffffff4e9d9f4eaf3f7fdcd7be6fdfffee00098f80014a800148c00ca8b091600301c183c0ccd5d3dba7ff3f8f9f0fcfffffffffffffffffffffa8cb04a12040802040403bf7cf6fdffcfefffdbff
  | 2, 2 => 0xfffff27ffffd64a95924fffffffffffffffffffffffffffe5a16ebfffffdb3ffffffffffffffffffffffffffe5a16ebfffffdb15cd3ed7b7efddb3676dbfffffffffffffffffffff7df7fffbfffffbf7f7fb
  | 2, 3 => 0xffff3dbffff3e4a950e4c3577ff00fdbf02a56703ffffffffffffe4a959e4eefaf3fded73e7fdfbfee22828205000803060e030ca8b091600301c183c0ccd5d3dba7ff3f8f9f0fccca8b0916003010002400
  | 2, 4 => 0xf2afd27fc1fc3f57ff3f15cd3ed7b7efddb3676db0000000000001b56a61b33574f6e9ffcf82a54393ffffffffffffe4a959e4eaf2e3edcd72e6fdfbbee5734fb5edfbf76cd9db6fffffffffffff92a56793
  | 2, 5 => 0xfffffffffffffcf9f9fcfffffffffffffb6edefb7fffbafbfffdbffffeeffffffffffffffffffffffffff2203ffe917ffea63feaf2e3edcd72e6fdfbbeef2afd27fdffd7f57ff3ffcabf49ff7ff5fd5ffcff
  | 2, 6 => 0xddfc0016e800159c037df7ff9285bafbf7f7680000001a5e9140000024fcabf499605b0fd5ffc6c5734fb5edfbf648919a4f7df7fffbffffdbb777dbf7bff27fdffd7fdfff3ffdec880ff7a45ff7a98ff
  | 2, 7 => 0xf2afd27fc1fc3f57ff3f3ffc880fffa45fffa98ffabcb8fb721ca9bf7eefb15cd3ed7b7efdfb76f6fb208200010000010202013efbf7f9685baffdfff6c5734fb5edfbf648919a4d5cd3ed7b7efdff7efeff
  | 2, 8 => 0xf2afd27fc1fc3f57ff3f175d1f723f8df92a04713fff2203ffe917ffea63ffffffffffffffffffffffabcb8fb735cb9bf7eefbbffffffffffffffffffff54343008ca306408100473574f6e9ffcfe3e7c3f3
  | 2, 9 => 0x3ffffffffffff92a56793abcb8fb735cb9bf7eefbbffffff9685baffffff6c5734fb5edfbf74c999b4c00000000000000000000a8cb04a120408932624903540b600f80f02a00303
  | 2, 10 => 0xfffff27ffffd7fffff3fc00241200010200010100ffffffffffffe7af5fe7f3574f6e9ffcfebf7d3fbfffffff7b5efbffffffbbffdbedfffefdfffefeffabcb8fb735cb9bf7eefbaaf2e3edcd72e6fdfbbee
  | 2, 11 => 0xffffffe5a16ebfffffdb3ca9b49ff06f0fd5efcfc000ddb40016e0001598015cd3ed7b7efd922466935734f25edfbd76cd9d36fbf7efefdffefeffffbffa8cb04a12040893262493dec880ff7a45ff7a98ff
  | 2, 12 => 0xfff2203ffe917ffea63fc000000697a4500000093f2afd27fc1fc3f57ff3f3ffffff9685baffffff6c32a2c245800c07060f03040810102001010000400f2afd27fc1fc3f57ff3f2af2e3edcd72e6fdfbbee
  | 2, 13 => 0x1a5e9140000024eaf2e3edcd72e6fdfbbee5734fb5edfbf76cd9db6fffc880fffa45fffa98ff5734fb5edfbf668d1da6fffffffffffff92a56793cd5d3dba7ff3f8f9f0fcc3540b600f80f02a00303
  | 2, 14 => 0xabcb8fb73fcbdbf7eefbc00000000000024488824ffffffffffffe4a959e4fffc880fffa45fffa98ffabcbcff735cf9bf7effbbcabf499605b0fd5ffc6cfff6f27fffbd7fffbf3ffffc880fffa45fffa98ff
  | 2, 15 => 0xabcb8fb735cb9bf7eefb8000000697a4500000093fff2203ffe917ffea63ffcabf49ff07f0fd5ffcfcffffffe5a16ebfffffdb3ffc880fffa45fffa98ffffffffe5a16ebfffffdb000377f0005ba00056700
  | 3, 0 => 0xcd5d3dba7ff3f8f9f0fcfcabf49ff07f0fd5ffcfcfff2203ffe917ffea63fc00377f0005ba00056700fff2203ffe917ffea63feaf2e3edcd72e6fdfbbeea28b822501481b57ee1b150d1c12328d1fd7adc7d
  | 3, 1 => 0xabcb8fa5214a9bf7eedb3ffffffffffff92a567933ff2efc5be0fc7ae0fc3fffc892fffa47fffa99fff6bff27fcbfc7f5fff3f54091412300d090004410a8cb04a12040893262493ffffffffffffffffffff
  | 3, 2 => 0x697a4500000093fffffffffffffcf9f9fcc0c022c1004284b1632485734fb5edfbf76cd9db6f3574f6e9ffcfefffdbffa8cb04a120408932624937df7fffbfffff3e7e7f3
  | 3, 3 => 0xabcb8fbf7fdbdbf7eefff3574f6e9ffcfe3e7c3f3000ddfc0016e800159c03ffffff9685baffffff6cf2afd27781ec3f57ff3b33564b6e9ff4fe3e783f3000ddfc0016e800159c03ffffffffffffffffffff
  | 3, 4 => 0xffff3dbffff3fffff6fffffffffffffff92a56793fff2203ffe917ffea63ffcabf49ff07f0fd5ffcfcfffffffffffffffffffffffffffffffffffffffffcd592dba7fd3f8f9e0fceaf2e3edcd72e6fdfbbee
  | 3, 5 => 0x3cabf49b705f0fd5ffc7cfbefdffff5ffbff7ffffaaf2e3edcd72e6fdfbbeea8cb0da12042893262c93ffffffff87fafffffffc5734fb5edfbf76cd9db6eaf2e3e94852a6fdfbb6c
  | 3, 6 => 0xf7b6fb7fdfbf7fdfbfbfc00114100009000004400abc2002520001bf6a61b15cf7ff7b7fffdb3777dbdf7dfffefffffefdfdfed0010406906c0c10640d0051029001e0340880080c00377f0005ba00056700
  | 3, 7 => 0x77b6fb5fdfbf77cf9fb7fffeebeffff6fffffbbfffffffffffffffffffffffaf3e7efdd7eeefdffbfe00000012148100000020befbf7fffd7feffdffffe5734fb5edfbf76cd9db6c0c022c58562c02042282
  | 3, 8 => 0xfffffffffffffffffffffffffffffffff92a56793efdfbfbf7ffbf8f9f8fceaf2e3edcd72e6fdfbbeeffffffffffffffffffffc0000000000006d5a986c0004db40012e000119803ffffffffffffffffffff
  | 3, 9 => 0x32a2c245800c07060f03000000000000000000000cd5d3db235e3b8f9f0f8befbf7fff87faffdffffcf7bffb7fdfff648959a4fffffffffffff92a56793cd502020200038f8a018000000000000000000000
  | 3, 10 => 0xfffbafbfffdbffffeeffffffcc0ffffc5ffffd8fffffffffffffffcf9f9fcc0000000000006d5a986c5734fb5695af36cd9db2bffd9c1fffad5fffadcffffffffffe1febfffffff3ffffffded7beffffffee
  | 3, 11 => 0x1220c244800c06040d023ffffffded7beffffffeefbeb8fbff5dbbff7eeffbffffedfffffdfffffefffff2203ffe917ffea63fffffffffffffffffffffffffbafb7b5cbbfffeefbbffeebeffff6fffffbbff
  | 3, 12 => 0x54302008ca10640800047ffc880ff8240fffa98fcc94d1dba75f3b8f1f0fc8ca8b091600301c183c0cfffbafbfffdbe4a948e4e8a0800dc02006d5a98ec4714bb1e5fbb72cd9cb6c0000000000006d5a986c
  | 3, 13 => 0xffffffffffffffffffffffffffffffffffffffffffffbafbfffdbffffeefffffffffffffffdbb777dbcd5d303a7ff178f9f03cc0c00005852044b1210cafff6fb7fffbf64a919a4fffffffffd7fefffffffe
  | 3, 14 => 0xefdfbfbf7ffbfbfffeffc00377f697fff00056793ffffffffffffffffffffffffffffffffffffffffffaefd6ffe1fcbf77ff7f11450e4000488c3264240f7bffb7fdfff7fdfffbff3550e4e9fecde3e6c2f3
  | 3, 15 => 0xfffffffffffffffffffffffc88096800092a00000fff6393fffb37fffb6bffffffffffffffffffffffffffffe5a16ebfffffdb03540b600f80f02a00303fffffff7a1eebffffffb37dc080fbfa45fbf290fb
  | 4, 0 => 0x884904a02040883060482250000c8d20463c280e2
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 82 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 82 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 514 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 514 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 514 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 514 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 10 0) :: stateWiresD n (ids >>> 10)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 10 0) :: stateWiresS n (ids >>> 10)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_127 == dom_127) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_176 : ∀ i, 176 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 207 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 192 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 207 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_80 : ∀ i, 80 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_112 : ∀ i, 112 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : ∀ i, 160 ≤ i → i < 176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_176 : ∀ i, 176 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_208 : ∀ i, 208 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_224 : ∀ i, 224 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : ∀ i, 240 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : ∀ i, 256 ≤ i → i < 272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_272 : ∀ i, 272 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_304 : ∀ i, 304 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_320 : ∀ i, 320 ≤ i → i < 336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_336 : ∀ i, 336 ≤ i → i < 352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_352 : ∀ i, 352 ≤ i → i < 368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_368 : ∀ i, 368 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_400 : ∀ i, 400 ≤ i → i < 416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_416 : ∀ i, 416 ≤ i → i < 432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_432 : ∀ i, 432 ≤ i → i < 448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_448 : ∀ i, 448 ≤ i → i < 464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_464 : ∀ i, 464 ≤ i → i < 480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_480 : ∀ i, 480 ≤ i → i < 496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_496 : ∀ i, 496 ≤ i → i < 512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_512 : ∀ i, 512 ≤ i → i < 528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_528 : ∀ i, 528 ≤ i → i < 544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_544 : ∀ i, 544 ≤ i → i < 560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_560 : ∀ i, 560 ≤ i → i < 576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_576 : ∀ i, 576 ≤ i → i < 592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_592 : ∀ i, 592 ≤ i → i < 608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_608 : ∀ i, 608 ≤ i → i < 624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_624 : ∀ i, 624 ≤ i → i < 640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_640 : ∀ i, 640 ≤ i → i < 656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_656 : ∀ i, 656 ≤ i → i < 672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_672 : ∀ i, 672 ≤ i → i < 688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_688 : ∀ i, 688 ≤ i → i < 704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_704 : ∀ i, 704 ≤ i → i < 710 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 704 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 710 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 z7_192) (range_split z7_208 (range_split z7_224 z7_240))) (range_split (range_split z7_256 (range_split z7_272 z7_288)) (range_split z7_304 (range_split z7_320 z7_336))))) (range_split (range_split (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416))) (range_split (range_split z7_432 (range_split z7_448 z7_464)) (range_split z7_480 (range_split z7_496 z7_512)))) (range_split (range_split (range_split z7_528 (range_split z7_544 z7_560)) (range_split z7_576 (range_split z7_592 z7_608))) (range_split (range_split z7_624 (range_split z7_640 z7_656)) (range_split z7_672 (range_split z7_688 z7_704))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 48 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_48 : ∀ i, 48 ≤ i → i < 64 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_64 : ∀ i, 64 ≤ i → i < 80 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_80 : ∀ i, 80 ≤ i → i < 96 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_96 : ∀ i, 96 ≤ i → i < 112 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_112 : ∀ i, 112 ≤ i → i < 128 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_128 : ∀ i, 128 ≤ i → i < 144 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_144 : ∀ i, 144 ≤ i → i < 160 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_160 : ∀ i, 160 ≤ i → i < 176 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_176 : ∀ i, 176 ≤ i → i < 192 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_192 : ∀ i, 192 ≤ i → i < 208 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_208 : ∀ i, 208 ≤ i → i < 224 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_224 : ∀ i, 224 ≤ i → i < 240 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_240 : ∀ i, 240 ≤ i → i < 256 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_256 : ∀ i, 256 ≤ i → i < 272 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_272 : ∀ i, 272 ≤ i → i < 288 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_288 : ∀ i, 288 ≤ i → i < 304 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_304 : ∀ i, 304 ≤ i → i < 320 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_320 : ∀ i, 320 ≤ i → i < 336 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_336 : ∀ i, 336 ≤ i → i < 352 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_352 : ∀ i, 352 ≤ i → i < 368 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_368 : ∀ i, 368 ≤ i → i < 384 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_384 : ∀ i, 384 ≤ i → i < 400 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_400 : ∀ i, 400 ≤ i → i < 416 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_416 : ∀ i, 416 ≤ i → i < 417 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 416 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 417 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304))) (range_split (range_split z8_320 (range_split z8_336 z8_352)) (range_split (range_split z8_368 z8_384) (range_split z8_400 z8_416)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 24 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 8 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 24 → Z 9 i = true := (range_split z9_0 z9_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
  · exact fun i hi => z10 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_127 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 6 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_127 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_127 roots_127 goal_127 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_127 goal_127 := by
    have h0 : isConstB dom_127 goal_127 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_127

theorem low_127 : Lower dom_127 roots_127 goal_127 11 := S_127.noCircuit

def target (x : Fin 7 → Bool) : Bool := (317524098838487266086782233989361958912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [5, 9]⟩, ⟨.and, [1, 10]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [6, 14]⟩, ⟨.and, [0, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, dom_127.testBit r.val = true →
    roots_127.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_127.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_127, Avail mask256 roots_127 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_127 hfan 0 roots_127 roots_127 rfl hsup0
  set out := (execN C.gates roots_127).getD C.output 0
  have hout : out &&& dom_127 = goal_127 &&& dom_127 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_127.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 128 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_127 < 2 ^ 128)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_127 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_127).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_127)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_127).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_127 &&& mask256 = dom_127 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_127 = goal_127 &&& dom_127 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63, hout]
  have hncT : ¬ IsConst dom_127 goal_127 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_127 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_127 roots_127 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_127 roots_127 0 roots_127 from rfl) hwsD
  have hL := low_127 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_100005__k11_aux

theorem PEqualNP.Outside.V_meta_100005__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (317524098838487266086782233989361958912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (317524098838487266086782233989361958912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100005__k11_aux.upper, PEqualNP.Outside.V_meta_100005__k11_aux.lower⟩
