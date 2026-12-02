import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128985__k11_aux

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

def dom_22 : Nat := 0x550055
def goal_22 : Nat := 0xcccc0f0fcccc0f0fcccc0f0fcccc0f0fcccc0f0fcccc0f0fcccc0f0fcccc0f0f
def roots_22 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_26 : Nat := 0x5050505
def goal_26 : Nat := 0x33ccffff33ccffff33ccffff33ccffff33ccffff33ccffff33ccffff33ccffff
def roots_26 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_28 : Nat := 0x11111111
def goal_28 : Nat := 0xff000f0fff000f0fff000f0fff000f0fff000f0fff000f0fff000f0fff000f0f
def roots_28 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0x33cc0f0f33cc0f0f33cc0f0f33cc0f0f33cc0f0f33cc0f0f33cc0f0f33cc0f0f
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xffccffff33ccffffffccffff33ccffffffccffff33ccffffffccffff33ccffff
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xffcccf0f33cc0f0fffcccf0f33cc0f0fffcccf0f33cc0f0fffcccf0f33cc0f0f
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xffccef0f11cc0f0fffccef0f11cc0f0fffccef0f11cc0f0fffccef0f11cc0f0f
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_22
def pairsG : List (Nat × Nat) := [(4, 0), (16, 0), (6, 2), (6, 22), (16, 18), (20, 22)]
def r1sG : List Nat := [4, 16, 6, 6, 16, 20]
def r2sG : List Nat := [0, 0, 2, 22, 18, 22]
def mpG : Nat := 0x3f
def pool6G : List Nat := [6622940233728]
def xsM : List Nat := roots_22.map (· &&& dom_22)
def goalM : Nat := goal_22 &&& dom_22
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x1ebf1bc1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x154000280028440044
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 23 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x32b4c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x38a3c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_22 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_22 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_22 goalM u ys) : RunD dom_22 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_22 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_22 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_22 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_22 roots_22 goal_22 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_22 goal_22 := by
    have h0 : isConstB dom_22 goal_22 = false := by decide +kernel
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

end S_22

theorem low_22 : Lower dom_22 roots_22 goal_22 4 := S_22.noCircuit

namespace S_26
def pairsG : List (Nat × Nat) := [(16, 0), (26, 10), (16, 18), (16, 24), (26, 18), (26, 24)]
def r1sG : List Nat := [16, 26, 16, 16, 26, 26]
def r2sG : List Nat := [0, 10, 18, 24, 18, 24]
def mpG : Nat := 0x3f
def pool6G : List Nat := [28699407679488]
def xsM : List Nat := roots_26.map (· &&& dom_26)
def goalM : Nat := goal_26 &&& dom_26
def NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe6e92260889112a078668e3228383a16
  | 4, 0 => 0x78668e32
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2829010101808080941400028002804040000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2e9a30d166883
  | 4, 0, 0 => 0x8b3
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 27 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xdcbfcb2
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe95bca94
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_26 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_26 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_26 == dom_26) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_26 goalM u ys) : RunD dom_26 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_26 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_26 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_26 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_26 roots_26 goal_26 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_26 goal_26 := by
    have h0 : isConstB dom_26 goal_26 = false := by decide +kernel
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

end S_26

theorem low_26 : Lower dom_26 roots_26 goal_26 5 := S_26.noCircuit

def isoMv_28 : List (Nat × Nat) := [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]
theorem low_28 : Lower dom_28 roots_28 goal_28 4 :=
  lower_iso isoMv_28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22

namespace S_30
def pairsG : List (Nat × Nat) := [(4, 0), (16, 0), (6, 2), (6, 22), (12, 8), (14, 10), (26, 10), (12, 28), (16, 18), (16, 24), (26, 18), (20, 22), (20, 28), (30, 22), (26, 24), (30, 28)]
def r1sG : List Nat := [4, 16, 6, 6, 12, 14, 26, 12, 16, 16, 26, 20, 20, 30, 26, 30]
def r2sG : List Nat := [0, 0, 2, 22, 8, 10, 10, 28, 18, 24, 18, 22, 28, 22, 24, 28]
def mpG : Nat := 0xffff
def pool6G : List Nat := [33114701168640]
def xsM : List Nat := roots_30.map (· &&& dom_30)
def goalM : Nat := goal_30 &&& dom_30
def NN : Nat → Nat
  | 3 => 1
  | 4 => 13
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x35c32c09
  | 4, 0 => 0xd3935756c9005fefa71b4180a66564c865e3413a5914c2b44a25592d3f3835163b7663c03b65a3ee30e36c592e253c9a184ca643
  | 5, 0 => 0xe22b9d0fc9b6fb73c84f0f715afd4e8e5863723630321bdb268f6411
  | 6, 0 => 0xe17a4c91
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00a00155540002a802a804444444400000a0b55554142a80000044440000
  | 0, 1 => 0xaaaa88891111555488880001111111100aa00ab54015556828282800005555
  | 0, 2 => 0x55445544
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x8203
  | 4, 0, 0 => 0x3258b4118ac42a40843052043152e41148843152d42a58843240b4524884118a04118e44314834
  | 5, 0, 0 => 0x462910c54910a03152c4340a92280a92210062a408f315245
  | 6, 0, 0 => 0x315244
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 31 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe4f0ff42e4f0e46c0000ffffe440e440
  | 0, 1 => 0xff6ee4fd1b021b931b0fe4fdb8bd00bd
  | 0, 2 => 0xe4fc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd280ff88d2f02d6c0077ff88d2802d08
  | 0, 1 => 0xffec2d7fd280d2932d0fd2f7b8880077
  | 0, 2 => 0xfffc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 17 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 17 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 17 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 17 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 11
  | 5 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe17a4c91dd7fd24dd3c3edfc943eba5988ce6c9a61c2f0b04aad13a124531d1e239d40661366386903f3aa1e
  | 5, 0 => 0xe374b20ee17a4c91aeb30c78ad69f7798908f220571d9d084f93a7ba4f6588613c68d645360efcfa
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1021010a101841010000200000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x145803688
  | 5, 0 => 0x2db68a0d
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_28 roots_28 4 s ws hint
  | 1 => checkCutEntry dom_26 roots_26 5 s ws hint
  | 2 => checkCutEntry dom_22 roots_22 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_30 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_30 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_30 == dom_30) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_30 goalM u ys) : RunD dom_30 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_30 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 13 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_30 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_30 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_30 roots_30 goal_30 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_30 goal_30 := by
    have h0 : isConstB dom_30 goal_30 = false := by decide +kernel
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

end S_30

theorem low_30 : Lower dom_30 roots_30 goal_30 7 := S_30.noCircuit

namespace S_58
def pairsG : List (Nat × Nat) := [(16, 0), (26, 10), (16, 18), (16, 24), (26, 18), (26, 24), (26, 58), (48, 32), (48, 50), (48, 56)]
def r1sG : List Nat := [16, 26, 16, 16, 26, 26, 26, 48, 48, 48]
def r2sG : List Nat := [0, 10, 18, 24, 18, 24, 58, 32, 50, 56]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [28699407679488]
def xsM : List Nat := roots_58.map (· &&& dom_58)
def goalM : Nat := goal_58 &&& dom_58
def NN : Nat → Nat
  | 3 => 3
  | 4 => 17
  | 5 => 9
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x4865758c3e7e6b9b392994c6
  | 4, 0 => 0xfdd5ff05e5f76e57d2613793a146785289844b517c91dd706b7e594c57e822884b2a0fba48ae7e7d4208f3753d29e40937833c5b292022971a9bd5af13a93b360e259482
  | 5, 0 => 0xc94cecab73562fac5ed914ca4c3906574b42de0630f56f511d5f388d10d86e840d863f3a
  | 6, 0 => 0xd2fd553f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a00000a0a000040400000404000282828280000282d0005050500050580808080808080941414140000000280000002800000404050504040505
  | 0, 1 => 0xa0a0a0a0202020240404040404040400028280000282901050501010505a0a0a0a000a000b41414001414140280028002800280404040004040400
  | 0, 2 => 0x505040405050404a080a080a080a0900010001000100202000002020000005000500050005
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2098ca41988203
  | 4, 0, 0 => 0x11c2e411dd0411e7241293142a46d41046d410e0d479d2e41106d429d23411d2c459d23411d26412823411d28411c834
  | 4, 0, 1 => 0x11c314
  | 5, 0, 0 => 0x2a1d23511d239288e908d44748daa23a4705008e11a00471c10479a46a01246d4
  | 6, 0, 0 => 0x11d234
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 59 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff8de00721cb801c872
  | 0, 1 => 0xe378d0038de37ff1c872
  | 0, 2 => 0x3ff1c8721cb8d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xdf228f0eeb55bc09a1d7
  | 0, 1 => 0xfa6a920eabf577e9a956
  | 0, 2 => 0x37edf84255195
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 21 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 21 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 21 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 21 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 17
  | 5 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe1ae9078d2fd553f9f8f37d799d4bb1798752a2e79ce71b5703156d36f3df6e166383af1642d3cde565f419e4c4eac303c2a20502c2c60d01bc89902144dd0220288fc8c
  | 5, 0 => 0xe3ab8e9fd2fd553fb6f26b97a03615265f4bd11c35a86cd82736583c1bd657a31bac6aad
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x84100061000a100000000210080100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x4498ad40ca088
  | 5, 0 => 0x2492492
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_26 roots_26 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_58 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_58 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_58 == dom_58) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_58 goalM u ys) : RunD dom_58 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_58 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 17 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 17 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_58 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_58 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_58 roots_58 goal_58 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_58 goal_58 := by
    have h0 : isConstB dom_58 goal_58 = false := by decide +kernel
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

end S_58

theorem low_58 : Lower dom_58 roots_58 goal_58 7 := S_58.noCircuit

namespace S_62
def pairsG : List (Nat × Nat) := [(4, 0), (16, 0), (6, 2), (6, 22), (12, 8), (14, 10), (26, 10), (12, 28), (14, 46), (16, 18), (16, 24), (26, 18), (20, 22), (20, 28), (30, 22), (26, 24), (26, 58), (30, 28), (30, 62), (36, 32), (48, 32), (38, 34), (38, 46), (38, 54), (44, 40), (44, 46), (44, 60), (48, 50), (48, 56), (52, 54), (52, 60)]
def r1sG : List Nat := [4, 16, 6, 6, 12, 14, 26, 12, 14, 16, 16, 26, 20, 20, 30, 26, 26, 30, 30, 36, 48, 38, 38, 38, 44, 44, 44, 48, 48, 52, 52]
def r2sG : List Nat := [0, 0, 2, 22, 8, 10, 10, 28, 46, 18, 24, 18, 22, 28, 22, 24, 58, 28, 62, 32, 32, 34, 46, 54, 40, 46, 60, 50, 56, 54, 60]
def mpG : Nat := 0x7fffffff
def pool6G : List Nat := [57338554619922]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 4 => 70
  | 5 => 1034
  | 6 => 1216
  | 7 => 263
  | 8 => 18
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xba397573b639981ab4e68cec9d7c3bd99c84969898d16d2c97b023d88f5c80188e8f63bf89f39d99820ba2ce816893187d15bb277b51efbd71a6de7371515f7b6d8b5dbb680b02a766deb2be66c7c79b64e04c47642f4bf861e2da9a60e8e6225eb8243a5eaef0e45d6bb5d85886c8d755a1b22e5581b5ac542ba2775215e5a95021571a47a26bb1447a890d4039630a3dd3e2503da0e7cc3bd7dc183a8fd14233e8071e2fcee9da2aadfa2a2a0f1dd4275702f52355dc5d1effd3851ca706fc1a99d7cb1a6dac6b1980c45018b1c3c6165997ac1400693c12bd2e3011a413cc108e22fc0dd8412f0c9d920308bc767c071d36ef04eb2f30049d60c10094b606
  | 4, 1 => 0xfec6d908fec29282ede60f58e145df6add90f6cad9274dc9
  | 5, 0 => 0x8d8a11608cf976708a6e8650870bc93084c376507c5782407c4978a0791b50407912a82071449360713d87406f8ba3106f1db6506ecb2d906cf939706ab7ecd068725c5066f6d0b065b28ea062ffd58060fd92e05f08ec105c22688057b8d7c0576b7d00563978e05621342054f123b054ab298053f0df60539ce4704eecfa204da1ad204c12471046613ae046529050456a6a80427357604025c6103fdf9cd03de9a38035c6f65034081690313722802cafc5f02b5df3f02a9540b026f0d000250d71c0239c01d020d472501e93a9701d8ee3e01ce68ed01bfb6ee01b1090d01abbd3c0158947d0152c38900bd66e40058c9b0004fbb63003702c900259651
  | 5, 1 => 0x12e99f4d12d2cf7811fa225c11aa38c5115fc416115d4d8f1128fa1c11265825110b2f8f10ebb2eb10da051010b310b410ac4fc1106688081054cbf4103de2d90ff9cdde0fde46a40fd06cf70fcb7ece0fcb1c290fc9393c0fb187ed0f9b0f900f72ef740f558f940f3401a00f1ff2370e38a86c0e01a07b0dfd695c0dede2770de0792f0d3bd1a80d2cbf5b0d1e37e20d1aafa00cd92d760cbd431e0ca0c86e0ca065c90c5cb7d60c20e99a0bcca7640bc2fe190baf007e0b9b72f30b2f8dcb0b0667310ae8cf4c0acae8730a7ca65a0a6da39b0a5f805d0a2370910a178ca70a150e6a0a0208fb09e9f70b09d6352d09ab8d65097b71c009457f6208ef9f4d
  | 5, 2 => 0x1ba08d301b9194651b884e2a1b77b8921ad145e21a22eb6d1a0f227719edebf819df8f9019bedc34199665981979e49f196784a018a9be2a189c46621891967d18454d011836395818080c2e17b029bd17a68f82175a6b991750f1341713a51f1706590416e46c1716bfd0bb16bfcba8169425d41684221f1681740a167c1cf9164bbd53164b6eec1618e9e71616aace161455ad160cc99f15c62b29157cfb5d15530d291516446c14913960148b9f8e14510e85143fa39c141c850014160a8413ea528c13e8eebf13d484bc13c4274913bc3b3a13951a5b1395154813596bbf13447f7413201403131b285d131659d61313723d1308fd0412ffa3bd12ee3387
  | 5, 3 => 0x25196ba524c86ef824bcb75824b3f5a1245685dc2454f20a244d35e523e4e18523680f88236517de23516f7723242bb8232181e422fa4bca22f1fb0d22d8c43622caf5ef22c3e88f22c2026322a787ef228871352259f4d622592bbc2230261521fc258121ddb1d921bb71b521a8547221893f4121802674215278f521299c5520ffb74d20efca2a2095766e207558c3204ebb66203d59282035d3cb20051bf81fdcef291fa03f8f1f3224101f181a001f0eeae91f01d4161ee9e4bd1ecb43901eb2fb791e6fe5d41e6015d61e4b542c1e2b7fc91e0b0e8f1d7005551d50b0641d4952da1d3b59231cb238c91c9be44b1c8dd62f1c726b991bfecab21bd76400
  | 5, 4 => 0x2de65b182ddfecde2dd8b08a2db82ae52dab6c712da81ecf2d7092d22d6fec2d2d6e5eb12d04249f2d030ebc2cc01e922cb919932cb5faa12ca107152c4d54db2c0754dd2bd9ba1c2ba7291b2ba1c9632ba150c62b06a0a22a8507712a7d7b632a6752092a51b95c2a4535cd2a28d6b729b6a53029acbc58299f1c8329877eaf297d54ba2978a531297650b529653c99294d145a28fc515228968f4d28709831285b17f32826395628081b3e27edbceb27b3a8fe275a5111273302db272702fc271e6b2626b8791b26aec6ab2674662326361d042633c2e526266a8025b70db025b327952591a7f0257bda3225658891255adc75255275ea254b8841253d41cd
  | 5, 5 => 0x37e4a5b9375591e536d2698836b4a99936b2afaf3691401f36572514362c237936152b563608c856354e39a43547b7ac353983c33520578835174e0234ff11b834f4b06b34e1642734d78962343454c5341b128c3403bc2f33ff02f433cd780e335ebb3f335b94373359b4cd333bf55432ea74f632e9367b32c601ac328aae9c3277738e3226f10a31fb0c6331cca9f431b86d2331642d0130f05c2c30e2e14530d2d52f30b73b71307d4d4430113ef42ff7e5d62fe0b1012fb921a42fa00e732f82e4ea2f4cdaf92f0f86962f0681d52ef0488d2ee50aa12eb44efd2eaff89b2ea43dd42ea1f3942e9ea4022e9450b12e8db6c32e7c01382e2480bb2e06f14e
  | 5, 6 => 0x4206898541f265f141ed72d441db6f3541d6be9b41a3897b418301204176ef3f4157b65c413a91934111b8d9410b474f40fe98b040836fa0406442783ff365a23fdefbdc3f564c093f08b3883ec2bc743eaefeed3e6ca6d43e3d75ea3e16fa3b3e1609683e0fdb333e0a761e3df0f24f3de702793d7d1d0f3d66a3ce3d5b7aff3d4b6e8e3d4497813d1902ef3c816be53c67f41c3c6617373c533bb23c4a7b233c432a893c0c9d3c3becf0563bc907423b98ae1f3b932ae83b6d818e3b4ad5613b471e783b41f0743b2ab9063b2091153abe72973ab19cc53a8048453a62f7133a56d2e53a5266af3a30c49f39871cc538ea872a381f7f58381c6818380ce173
  | 5, 7 => 0x4e91af0b4e83d6b74e5e21f94e3b32814e25a11c4d87275a4d7984074d553e544d34cf364d0ab1b84cdbda234c11cff04be57d224bc643a94ba13c814b99cc0e4b6906f34b3233fa4b0b2a554b096a9a4aeb13804a9270674a7fd2b74a2a87f44a17bd044a05fe8349f7cd4d49ef01aa499ef5e949329c3348ebbef3488bc4504862f91e484793d1481b4c7c4802599047e28d1647a4df6847a2875a476af2f3472bb102471d502f46667e7e463f135c45610df04535bb2a45313fe54520db8f44dbad12448316fc44619ca44435c6a6440eeb6c43ef17ff43a6a368439ec663438c504a4366c0f043145cfc42f2c02b42d1afb142b55b44424c9f65421463e2
  | 5, 8 => 0x5a6e32d05a52f099596f3d98592bc92558c1cc7b589f390358934f1658727d385824593e581ebf6c57d2749257c93748577e19205748608c5735672757283a3956e7f5f556980c11560c697155e22ff355dd4eac55c0884d55a6e017558c926a554eab3e5544f38355426c6054eaafe754e0b0f454682c5e546455c95437021753eea3d6531fd13f52f78fca52ee388452b740a252a3afde52803399525811ec524db8d4523e797851b4a32f51ae8d175196e6aa5152ac87510c4bb750c5e00850c3ed7650c0d4a850aa672350679eff50109aea4fdd29184faa9c6b4fa068874f91f95b4f7ff5bc4f7a5bea4f4e28184f38acb44f13c3184edf181a4e93bd53
  | 5, 9 => 0x6821e148680b02a7680783106802417e67c6d4a56791b2a26715c40e670c2e8b66f9d28a66c7c79b66c296e466986fa26689850b6668261a6605120e65fdb38565a4fec865a420bc6579bc496556dc7d652e3ff264fb0ad264803dd76469646e63eb0dae63e07ada63a683b2638cadb662ec3f9162d5b6ff62b1f886626db395624f6b17622c261d61e71c7c61e2da9a60fbeb2a606f219a603e1a9d5fbe24015fb646a55f24b4b75e9178815e89a57d5e6b8b3d5e6ac2e25e10b2275de7d9f75dd39e4f5d5909905d29c8dc5d20a52b5d080de55d073bf65d0684e45cf69c6e5c30da875b3c27105b2a7f6a5b08ef9a5af9c4db5aa8cf805a9f5ead5a7316ec
  | 5, 10 => 0x74e42fef7498bf3f748b8f5b745aa664745954d1741a33dc740712cf7403fb6573956551738ccbc073876afa735ffaa7731e42d0730c6d8172c13b56727f0ae372476edb7208d8b971b9798f718c7ecf7139574d712ff004712e9e7170fafa6970f9edca709e7c977062330f6ffc69ea6fc9f5b46fc7f34d6f917dcd6f67211f6f25da1e6f242bf56f1f74de6ef7ffa76e61529b6e22aca56dce5a356da39d616d8ba2036d8b5dbb6d5d9b266d1156f56d002ea46cee94986cec84776cbdb6486cab9c3a6bae3ef56b9f86d06b4c97a86b1824e76afd430e6afb99d16af7f6456ad7fc646abf91e06aa3a3d569b05bbe6980e5da692869e5692156496874d81c
  | 5, 11 => 0x8284aa49825621e4822a7c108224539481c9ed6681be782e81b2b83a81b0940081768b4f811ce82780c04146808d19e5805ebd4d80278f9c7fbc3bc57f80a8c87f750f967f3043a47f2b6b847eb66a3f7eb1294f7e9f53407e8a23957e8200c17e55d5257e4117c87e21e7147dbe27a07d7af93b7cefbd2e7cd578b27cc248337bf0bc027b8ecec77b64ea7c7b0945b07a65d6f37a5e1c4a79ba4a0579b910d27974ef61794d2baa7924051078df31e878bb18ac78a7453e788ea0da78870515787e8fb177c3759f77923f057731c92f76de767c76b2215a768e5a7276613eaf75f7480e75d0b7e475ad3f077579785f756b5b2c7569278075338f19750b7508
  | 5, 12 => 0x969a109a95c5767595ad485c955a3988954b220b94516f219436542593f15a8c934a6f4592ba5f14927423bb923ee071922d136491eab68f91736f0c9153a4b59152fdbe914c0253912d1bc390fb1eb89070b0a29068d84c8fc414298f9dc4538f59bbec8f496d5b8ee5a7cc8e7536668d45fa428d0d73018cf520958cef89a58c995dc98c36001a8bf342958bbdcf228b5731a98aad64288a115d9489eff0f989ca6a3589a164cb8992d05f89065b9188d97ad387c0e5c5879c9424876c159c87149edf8676ae6b8641b290863d7b0986318a7585d4937685d3f3cd8555327084dd6e9a84511f0983aa441583990ed2837f81c28367173e83534ee88306d415
  | 5, 13 => 0xacf8e622aca50abeac83ff05ac5ddce8ab4e15dbaa9f09c4aa7dff71aa767363aa17f764a97a545ea95d6073a914e32ea8f54952a806e3e9a7e66b31a75f5d7ea7534911a6e64934a6df622fa51cba78a4eb5f25a4bafda1a3dd1437a32889e4a3285b92a21ca0d3a1f6d497a1c5eca6a1904741a13468d3a115a8f7a0e39f8ba00c23f89f99378f9ef1ea739e8c104a9e79bd7e9e70e4ad9e60c7079df7941b9c95e9e59c20f0f59bfec6959bc705099b7dad239b77073d9ad409a59aa4efcc9a894a869a5b62dc9a56c06e9a3a94109a2b1a9a99c4c6fa99b8c00699440edd992f24c8988a2cca985248fa984c50dd98467496981e2e48972c0a0e96ec642a
  | 5, 14 => 0xc50593d4c4db2ca5c4a5b42cc4350e28c33f7ee1c2c42a47c2b21393c2a96613c201364cc1ed3a8fc178862fc1683491c1414035c075afcbc0747e8fbee5c5e1bed52e7abebddc31bea9c8f6be1689d5bd4af96bbce5feb3bc71da44bc3fa53cbc15df90bc0cdae9bbea85adbbc0e563bba98211bb7f1296bb347764bb164bf8b9af9833b94723e4b944e160b8e22489b8b00e46b872305fb7cec1a2b6bcc2cdb58557e6b5604c5fb510abb6b34d6230b2052e07b1e5f556b1bf514ab1637052b108cb8eb0c6e5fab0779d20b0538670b04277f7b03b73f2b00a36f4afac0cb6af8d8171af1a16bcaf168e96aea10d7fae78cc3badf92699adade6e6ad2afe78
  | 5, 15 => 0xf49dc56ef4945aa7f2f379f7f26233c7f170e5baef39fb59ed76e596ebdfe1e1eb4d9490e860b6e1e700da8ae69dd38ce4bff51ee4940a8fe46d1633e3d45e50e3d11a94e301de18e20a91ebe0cc8f65dfc5cb7ede91b940ddccefadddc21089dda5fe18dd4e4e13db31b7dcda7b47b8d9e4bbb1d98f5bffd96a3587d7a66800d731b3a0d6f5525bd6e7d7f5d63f7f27d5f02a8dd5a35af4d5275f9ed50ebf3fd4e65acfd4b294dcd45309e9d3d4c812d3cfd4f5d362c4b3d2a78970d20f31b5d199a393d150430ad1464417d12d7542d0a51e95cfd2e8d4cebae2d7ce5f080ecd9f328ccbe2bb02cb24d9d5c9ee7ca8c867d22ec828a13ec7abe768c718de67
  | 5, 16 => 0xffdb67e4fce6dd56fcd8778ef9024ff2f87ee0f5f7ca7d9ff7bf1107f77b4394f4a7c461f49fc73f
  | 6, 0 => 0x73cabaf06ecb2d906e2ddbc06d489cd06af0f85068ebcf2067e1ec9064abe9e0645cc0506134596060ec49105ffcaa605f1af8705f0ed4205f08ec105e486db05d8da4d057b8d7c0577b48a0565f0090564767d056053e0050aee2104dbbacd0488d1fe04834add0479d2ee04206e240419fed80417884a0406ae4d04026b0903feb4c003fdcd6903e0425003d607f503cc3fbb03b8275c031bbb560314b1e602b5df3f02ae82c60283bd3b027a4c73026d4fb40267970b0253f204020287ba01f0270b01d5328601d0424901ce68ed01b5f1d601b1090d018e738801689d260162338f013805ee012ae32a00dcd16f006b74420053f267004ab14300353045
  | 6, 1 => 0xef75dc40ee07b460e5a442b0dba92800db6d56e0d9bdc660d448b8c0d4243070d3bac7f0d3050e80d18341f0d0c25610ccc0f4f0cc8f03b0cb652ac0caf7a2c0ca11ccf0c8fe6af0c7e64e60c7b098d0c74c5620c2859e60c1a55ad0bff25b10be764400bdab3800bda8d500bc5eb8f0bc456450bbe3da60b9b72f30b96ad760b796a7e0b49a4bb0b36f1730b1203990acf631c0ace96460acc1d080acb54100a8439f50a7d1f200a641d1c0a3e8ed40a3587020a05ebab09e00587099e4d01091b4521090f3d3b090390ad08ef9f4d08a6e86508a4a6520899938f08514989083918730833e31d082ac28b08199e0b08028e2a07fd679307e74d3907a3dfe6
  | 6, 2 => 0x16bb062b1629f6f5161ab70115ee07dc15ce39f315ae5f6915aaf85015a17adf15a10cab15a0492c1599a0421594e3d31580f819157cfb5d154434ba154376031514191514bded3614900180148c73e3148b9f8e14014c8613f1ffef13eaf83d13e58d0f13e4b8ba13b66258138056a9137f82541352fa22133ab7ef13231ff11308fd0412ff409512fb2357127a2f55126095711218bfa3120e5fbd11f55a9411c8a4ad115e366911532f8611059c6d10faba9710f1f4b110d9ca2310a8a3211072c227106688081055a0491054cbf4103de8d0103cb59a10300e94102b22710fda308c0fcb7ece0f95e5f40f7690100f73eee70f6a7a160f6844df0efa62fd
  | 6, 3 => 0x1e6ff9ae1e6b194d1df015871d7eb7131d6e9cb01d69efa41d4d9b2b1d01d5ab1cdd1df91ca9f0671c9ebea61c74e4751c726b991c62e90c1c5158cb1c00887e1be3d1aa1bd2fcd71b9275331b73b3691b6bc6291b40efd71b32c08b1b14d5121b1474b21af76f701ae904de1aa4217b1a77c7a71a45e1ed1a0f227719ead2ba19ba16b719b62a1819aa5ef619aa476d1968f4261964aab41933af3d1912f9a0190a4024190320041900e65918f41b8318dcb5a318d5969218cd64ab18cca47a18cc313f18abae791868507f1851c52117f23f0017c8301817b72a4317b655ee1742d388172ce09d171c3fc81712e7311710436f170f6f1a16fc25ea16c101f2
  | 6, 4 => 0x268fce3e26897167267d9b4e2679758c26753ad626749b652668dd29264b6f83264772c7260cd7062606041d25c4d10b25b70db025ac173d255adc75255616f8252c03372527c3a024e6281524dc54e824bd72a324af3024247721902453ce1923e52b5a23e1958623c2f59923aab94f234c314a2349e505233cd10c22e7fc8a22c1c2a622bd293722ad7109229dc06a2297e271226cf8c4225c2e102242d060223c2a7a22149b1d220a62d62206e6a821e464a8216b000f211f435e20ffb74d20e09dd12078518b2045ccf72000567b1ff3064e1fdcef291fc975061fbf191c1fb2e6441f7abbda1f6d2c111f11741a1ea15f511ea00b691e814cd81e793313
  | 6, 5 => 0x2e9f78572e9ea4022e999eb82e49003d2e44c4e12e3dd9972e32c1422e2480bb2e1cd8122debba182deafb612dbb551d2da219692d815d892d6ea0512d643f482d52bf8c2d44148d2d3ce3032d2095b22ca8d1e42c93eae72c93d86e2c8c3e182c2707b22c1480352c0fc8bf2bfc27a92be828c82bc5e5aa2ba6c5f32b9099ca2b8020de2b6a267e2b1b8eff2affdf1f2ac045012a9aa8b92a9950a52a8caeaf2a8790be2a702a0b2a2c0b242a24655e2a195e2d2a122ca329edad2129d7667529b427c728fe6d0128fc515228fa8eab28f3e56028e1c41028d6cd9d28556a7e2841b5ce27ee6929276ff259275ab09f2759ec60272f3afe26d29bf22693cda3
  | 6, 6 => 0x36f661e836ca0a7b36c1626a36bd161d36864a973681851a364e2ef136152b5635f6d61e35ac6ca835494c9e3537c3d835202604351cdba63510930434fde3ee34b46841347be18434758a0933f5626833cc832633a540b4335b9437334e7b94334ba6d9334907cc3325fe143322fe003300027932f5f8b732d04c7a32af39c532977c543280db6f3259496d32150cfc320d0d7831d5c3b231cca9f431ca2eb731bc07d731b1c5823173b69d31642d0130e42f9630d4066630cccfc930caac08309e0d88307d75ec306fb576303de6f23023c534300ad86e2fe977eb2fdbeb842fbe8ece2fb6f4782f8dc5592f3ee5972f33b9ab2ef0b2372ecc07262ec36d95
  | 6, 7 => 0x3f1c20c33f087e6b3eeef8253eda83553ed999b13ec1997d3ebf44e13e9cd27e3e831c4b3e4ef0c73e3d75ea3dffb8e53dfba2d23df499fa3daa0c893d8dad733d66a3ce3d64e4133d56b5823d0b12273cc0757d3c7bb87f3c5e25813c4cfb143c4a7b233c3e253f3c0bc0ef3c041c523bf6d36b3bf16a633bddc80b3bc7f6e53bbfd1d63b90409f3b8f81e83b434db63b1b8c3f3b1acd883afb573f3aec76c23ae54d293abac5563a384b9e3a0058e139ac906139538910391fe1e83900287238d6bf9838c0158638a374e4389bb6113877d07238643a233851c0e8380c1a8737c2880237ba96c937a1ccb0379ffc32378d6e2b37761b5d3771cf083739bfc4
  | 6, 8 => 0x4837852f4802599047febe8c47a9fbd247878d87475bcaa8475292b0474629604739a1cc4708af1f46f251e246a69580463f7de1463dff5c463a0c2645f541c145cef4a145c405df45b9ca6745b5d21845b3af67452e8c564502190f44dbad1244d3497544c30f8844b485bb44832e7f448103d9445e1ba744101ca843ddf8bf43ae260043993b224385d523431d74f7430f55c642cedab842996456428b1bb8425979e442385dd1422ea46b41ed72d441db6f3541c2ee9641add2ab4199e8ef4189cf5b41682c4a413a91934133801d412859a34125348f4112174c405b1ec34052fc49400ca3f93fd4fd803f7df2123f6de0e93f691b6c3f37539c3f2e4c02
  | 6, 9 => 0x52c4585752abef3b52a5e69f526350c3525437d05202bd0451b3fd6150f9464650c704b6509f74ea509e69c150908cc050495e374fe532014fa792c14fa4fabf4f7b303f4f6c0f654f666e694f5259324f07ed544f05ab8b4eb69dd34e7949704e70b84a4e5424cb4e4e02994e0bb66e4dc4b1344db1f9424d712d4e4d553e544d14f28d4d0f740e4cd359394cc9ac494cad04f24c4ed2444c4a8f804c49e4e84c49d0c94c2e4ef44c0d82b44bb084194b86bb114b77a3314b6ec2734b027a0f4addb07c4ac8185b4a7fd2b74a128b4349fd507449b7308649b4973149aeb0bd4976375e4968b5bc4959e1b74939d9cb49310f4348ceff7348b25dcc485c04b1
  | 6, 10 => 0x5f1242735ece28ce5e1246ad5d799e0d5d392c2e5cae24925ca9ea7c5c01b72e5bec82db5bbcfe8c5baced635ba9423f5ba3726e5b4a4a215b3261365b28be965b0f42f15a7316ec5a5558095a3636405a0cd42e59ae713559a8eaa559a3f08d596cacad5942e219593f9bb558d9169658ccd0fa585ce0735835ef95582b078f5821cf97581f93c1581566475810a0ca580b67545801fd91572e0e8b572aa1a9570d3c4356d0d04d5683bad5566a3280561e846f55b2978555aae9f955a6247c559ea5d85589e204556c01fe5500512f54e40eaa54df598f542d0d7e53d9cd3053b3f3d1538273f95340f942532718c952f3ce0f52d2492152c8ac2f52c87e19
  | 6, 11 => 0x6c019e1d6bae3ef56b3239706b1d880c6ad85c386a9886566a4ff6426a48d73169ac87856954d97b692fc86e68cfb52868bc4976689c5f0d67f9de9067ef0ea067c6d4a567a3cc75670a286566d01a8f66cf2e0e66aea64e669573dc66907cbe6616f5f1661062df65deb6c065dcaee665a4b074655dc8f16556dc7d6524ae5e64de864b645a73d064177bce641054e863c08746639fa4d5639c8fc863891b3c637b2c226358dad96315f3076304fc6862e0fd0562d5736962c5624062ba10a1628844756279fa14625fffc2623312916203125961e77c656125490b60cba1d760c06cd46062937e60547f3c6053bbe55fda46085f5d8e155f35f0995f1f783c
  | 6, 12 => 0x78a89a5578a27b9d78914c0f7856f30d7837730b78352a8678192d337731c92f77049cf476b2215a76a859d5760ce95675e0b18c75824ec9756457f07551b7707529b0b7750d3b92750a50b874ef1e0a74a9830a745954d1744c343b7435034573af26d0737da375735440ee733cb358730c6d8172f6479572a9da8972981496725d2ce271e674e671de74b871c3083d71bc2c09717eccaa717e4e2271489c5c713da61d71311007713051e070f8ab6770885186707fa120702ae50470298a8e6fd161d96fc95b1b6fb6c4606f55a3cd6f5196ff6f46ebf26f25a9386ef930d36e98f9146e80dd216e0659a76dea48406d738d916d1e9de26cf5bf7d6c8815b1
  | 6, 13 => 0x831083b38310468c82f05c8f82aa11c282a93d6d829fc5f68256026b824975bb821cf42d81c322d181c0355d81b498ed81b3e97181b2b83a814ede078135905080b199678093d2858090ad85806cc9cf8065ae047ff2a3b37fd2c5617f5596487f28cd6e7ed0d1117ecb75c87eb988f57e8fa0dc7e4279557e2efec97def5c557dd485bc7d908d537d73df1d7d6cbb227d6455857d4264927c78b65f7c09e8487bfe170e7bbc7ded7b828e0e7b7b64647b7809c97b64ea7c7b597ee87b1814187abe81737a9e09e17a88cd737a72b2747a4d5df87a4928bd7a15204d79d0db1b79b910d2797e162d794dffff794d2baa79457aea7924051078f9e33078e1635b
  | 6, 14 => 0x8e73f2e08e3f95898e19a0e68d666ea28d33f74d8d2565158d1684a28cf520958cdc88a38cc88e788cc75e008ca824cf8c90b5948c7bcd628c6f4db18c3f132f8c3ed7538c2f61e68c0431338bdc23338bd385508b0949aa8aeeea868acc988c8abc87638a9282548a6ef6aa8a3d997c8a2954ba8a17a3148a0940ed89ee7c7a89e7fe1589d9bf1d89a164cb88ffa1f088da588588a321a2887c2fb58783a2e4876efd258730e7338730977f86e09c9386b9d330868d60ed8648efa386318a758626418285ca1ab885b5e650850c08f484dd6e9a849e5bab849976408484817e844ce05c841eedb38405e11f83dc4fc783d6e4eb83c50d6a838f1cd08385140c
  | 6, 15 => 0x9e02cf069dd811de9d0a80149d0361039cd823359cb32b199c84b7a89c5980089c0957f79bf823529bcaaf979b06f2749ae531309a894a869a62fb369a462f7399c4c6fa99c463d299b32e4e996bb4c598dea19798dde2e0988dc7ea9884efe897a5f610979bb9639790d5bc976dc65e9719ef319718b113963cb26e95e51574958c38249563118a94e33b39949eda099446f146943f86f4943b12979401cc9e93bf99769370d5a9930e45b792f0429c92ad4634927d2fa4927423bb92716bf89233e60a920ed1d791a3fccb9168240690b2a0fc9098614b9070b0a28ff3b6008fdf97088fa683c28f9dc4538f81d11d8f31b6278ee93c2c8edb25ef8ed47d05
  | 6, 16 => 0xb56914afb4f037f3b4c3fc62b4bffec5b43381eeb3c68413b37e3cd0b3662a52b2f7bab6b2688431b1d5d41db1cbc3dfb1cb7437b1af7434b173f272b1501ca7b14472a6b0894a5bb03b73f2afe836ebafce6e6aaf889123af0dcb3fae816f54ae78cc3bae4b44e4adbc10eaada6db6cad50d03bad35db03ac31d9dcac1fffb2ab5d056fab13cc82aa88688aaa70cdc5aa0b24a3a9e6a521a9321c01a8f54952a8de4f12a8a9700da88094f2a7b2159da7a461b3a7514b3ea6843c59a67f7cf5a5f69aeda5e07145a56d080ea4f0a306a434c3e6a3eaf04fa2c3edefa248c500a223e2d2a21ca0d3a1bc92ada1ae3550a0683bbd9ee849e79e91dc4d9e6ff5f9
  | 6, 17 => 0xcf8e8bc0cf11825ecec8e3e6ce5bb87ccde841faccf0d67dcc6db820cc0d25e4ca7a0f9dc9842ed1c93a2125c87ea608c8037b87c7d06a8cc78f018ec63f6d76c5c18794c5483f88c50593d4c4b9bd37c492eaf1c3c15dcbc3b825d3c296d134c2806fa9c20c41b5c20ad678c1afe529c18bfff6c1683491c1414035c138dc98c105eb5cc0a57f04c09e2badc096a76bc075afcbc0272702bee18b55bea9c8f6be5e73cbbe1ab522bd0aafa5bcda4e93bc0cdae9bbec2dc5bb9fd106bb2d11edbaf97802bab11c8bba21208fb9d0cb4ab9bfc0bcb9af9833b971531fb94d4ae4b8f243dbb8c5e0ecb8b00e46b869af75b7540012b73b79cdb7076a2eb60ae20b
  | 6, 18 => 0xfc4b234ffbe4ee85faef75b0f80dbf99f7bf1107f5e4981bf4501da9f3f95e36f3332e22f220653df1ab0f8cf184b51df10dfa6eef700a3beeb7f4e9ee452d7beda33940ed6b474dea9ac4f6ea2ae99be709f691e594416de498c18ce4166314e414e5ede3fe4f6be28fb63ee1f78473e144a04ee10797a8e0d3990be0d1f76be0c006f3de66fa38de4030c5dda7410bdd804cafdcb4bc45dc6a5a5cdbcc4ec4dbc130ccdb8517cedb7b7bbadb544887db250ce1d9f8ffbcd96a3587d9244ee1d91ae0edd89745f5d739495ed6a6697dd66365fad63f7f27d63859f8d3cfd4f5d372282fd2e0127ad232abfbd149a1cdd112f85ad073d3fad0481906cfac02bf
  | 7, 0 => 0x28d6cd9d27dd5e9b270fe1ba267fab5425f45a0a2535193623bc3a9b22dd9ca4226651e721cd342321cc15b1209953102078518b1f7c0f2b1dec13431dc3af571c004cf21b0c963c1a3d9d9119b565d918c456a217b655ee1712e73116d39e66154376031539161d1355d8d112a14670129cf0fc11f3356d1168d0ce1102bcb910e18bce10dcc65110c9375f10c692c6106662df0fda308c0fcbd32f0f9f7bc20f9ab6450f1004450f0569e00df60a700d603d620c9289f50b5e997d0b281df30b1203990b0d3e1c09ec976e096e60aa06605fe6064671b605ae739b040787cf036994cd035c15e301dd375501d871d80095fe58005183e90043396a00124ee7
  | 7, 1 => 0x5467a6c8545e8bd252d24921523f3cd552013f2e50071d664e0866dc4d54d3a94ce1e6e64cdf4d914c8498174a8681084a7d49104a70dfc049b730864968b5bc49310f434806637247fdffd5475bcaa846c3f182463c5ecc45e33866456314314515da1743a6af29420539b541c788de41add2ab41682c4a412a6f4540d4c2e94031f7c54014b6a63f7531833f2ed2b23f087e6b3ea55e613da594033d3394073bb55b303b0dd74538fce69d389af75a381f7f5837f56e2136864a97364db4603583ffcd3490b0e333f56268333fcb4b33170ad732c4db0d328a33f031c95a623182827d2fb477982deafb612d4f1bbe2a9c8e8b29fd525229a42bec28e1c410
  | 7, 2 => 0x92ac877d91ff33659196cede90cb0ee88f69c98f8efe3bb08d99ad0a8ac2c8c989b29a0b8730977f86b9d33085d4c82285d3f3cd84de9fd183a8330482aa11c282a93d6d8159b5297f28e16c7e2efec97db383d37ccd7b8e7c77e20a7b62296b7b5fe0e67a9c241079f8515f76e7eac776bb935a76a859d5754bf8cc750a50b874685c7d736dd1a1722e1b316ed031436df76dc76d738d916cd73de56c9c546d67852a30655fb6a1655dc8f16505540264c2a183641ad7b96304fc6860921c7d5e5d17965decdf255b478ae55a81a7f05a55580959fb86ad582b078f58264212580ec50a57e336d557e2781e56ccb4fe55d6a59b558e07235520dbb95494958f
  | 7, 3 => 0xed559ffbe9c6e66ce718df22e5223ad3e3fe4f6be0d1f76be0006a45dc4f0541d982450dd612b6f2d5e93bbcd459facdc872f5e8c738785bc62e3ea9c5483f88c492eaf1c3d03564c3c15dcbbf16e425be012b86bcda4e93bb1071bdbad97facb81aee53b563c73fb3e008abb0128facafb2c151af6a0245ae3e3fdfad97bf2fad39bea2ac1fffb2ab745361aa8edb3caa0f0842a9a85a4aa921514da7e4669ba2130047a1bc92ada02e17639fd82e499fcf63619f5840cb9ee849e79cef1a329c0957f79c0899409ac66fc39aa9dbf79a44a59199c463d298dde2e098b6ee84988dc7ea97a135e59719ef3196cb22e993dd575c93b1d1539374892c9373b4d7
  | 7, 4 => 0xfefc9648fb08b190f65de482f4d5c5ecf438b0cef1e2ab49f10dfa6e
  | 8, 0 => 0xf438b0cec872f5e8b88e7d9fa92b7524a21300479c08994085d3f3cd8159b5297d2307bf4a8681083ee011901a3d9d911a38d8140c99170a096e60aa033d054702274ca801faf53b
  | 9, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa000000aa0000011111100111111002aaa80002aaa80004411441144114411aaaaaaaa000000015401540154015400888a2220888a2220505050505050505
  | 0, 1 => 0xaaaaaaab1001100110011002aa200002aa200001155115511551155aa88aa88000000014141414141414142aaaaa80000000005555505055555050
  | 0, 2 => 0xaaaaaaaa00000a0b540154155401541622222a2a22222a2c444400044444000aa008800aa00880154011000000000022220000222200004444111144441111
  | 0, 3 => 0x88888a8a00000a0a4444444444444444000028280000282d550505055505050aa0000aaaa0000ab1111111111111112aaaa828088888084444404044444040
  | 0, 4 => 0xaa00a0a0aa00a0a000015554000155548888a0a08888a0a551155111111111122222a2a22222a2b551110015511100002aaa80002aaa804411440044114400
  | 0, 5 => 0x88888888000000000154455401544556208a20880088008c400440000000000aa00a00aaa00a00b55554140000000008a208a208a208a25500550000000000
  | 0, 6 => 0xaaa0a000aaa0a15401544554015446aaaaaaa8000002a805500550055005588880a0a88880a0b1155100001540002aaaaaaa88a208a24444505044445050
  | 0, 7 => 0xaaaa8888aaaa88891001141400001416aaaaaaa80088008c4114411000000000022aaaa0022aaab55551110000000022002000220020001111555511115555
  | 0, 8 => 0xaa00aa00aa00000111111111111000022222022222220225555555055555550aa00a000aa00a0011111115511111156aaaaaaa802a802a8055005500550000
  | 0, 9 => 0xaaaaaaaa02020203555555540110011000000002aaaa2220000000055005500000a000a000a000b11115555111155540002222000022225555505055505050
  | 0, 10 => 0x22aa000022aa000000015555414222222a2800000005500500000000000a8a8a0a0a8a8a0a1555401555554015402a8000002a80005500550011001100
  | 0, 11 => 0xa0aaa0a0a0aaa0a00044000000440002aaaaaa80000000055005555000000000000a0a00000a0a15401440154014402aaaaa802aaaaa800000010100000101
  | 0, 12 => 0x88888800000000015445544400440046aa22a222aa22a22111110101111101000aa008800aa00895511551155115512aaaaaaa80000888d555555500440000
  | 0, 13 => 0xaa888888aa888889555141415551414000000002aa82aa85555555511111111aa00aa00aa00a0015540000155400002aaaaaaa800888888000000055555500
  | 0, 14 => 0x22222200222222000014141400141416aaaaaaa802a82aad555555555550000aaaa000000aa0000040555540405555402a8028002a80280011001100110011
  | 0, 15 => 0xaaa0a0a000000000015401540155555622aa22aa22aa22a8044004400440044aa00aaaaaa00aaaa00000001100110022222020000000005555555511111100
  | 1, 0 => 0xa800a000a800a000015415540154155400000002aa22aa20055555500555555aa22aa22000000011115111400140016a802a82800000001111115511111155
  | 1, 1 => 0x222200002222000151515150000000000000000222222225555555500550050aa88aa80aa88aa8155551001555510008888888088888885554555055545550
  | 1, 2 => 0xaaaaa0aa00aa00ab55554141555141400000280000002805555545455555454aaaaaaaa02020a0a0404141404041416aaa88802aaa88805555444411110000
  | 1, 3 => 0xaa0aaa0a000a000b54015401540155562222220222222205550555000000000aaaaa0a0a8a8a0a11001000000000002a2aa8282a2aa8285544544400000000
  | 1, 4 => 0x8888aa88000000015555555401500152aa22222000000005454545454545454aa22aa22aa22aa224400440044004402aaaaaaa80000002d555545400000000
  | 1, 5 => 0x8080a0a08080a0b11111111111101022222222222222005500500055000000a2a2a0a0a2a2a0a00000015400000156aaa80002a2a00005055000050550000
  | 1, 6 => 0xaaa0aaa0222022215555454400000002aa22a802aa22a805555550000550000aa88a080aa88a0800001540000015402aaaaaaa800002025054505050545050
  | 1, 7 => 0xaaaaa0a0a0aaa0a11111555400004446a2a00002a2a000000000000445544558888888888888a8b55115510011001108888888888880005050505050555050
  | 1, 8 => 0xaa00aa00aa00a154455401544554020002828200028281111111111115555888888888888aaab515155540000000222aa22a802a802ad555545055555450
  | 1, 9 => 0x8888aaaa000000004444444444004402aaaa82828a8a828000000004444555500000000aaaaaaa15555555400440002aaaaaaa802a80004444454444444544
  | 1, 10 => 0xa2aaa0a0a2aaa0a15555555444004402aaa82022aaa8202555555445555554400000000a8a8a8a95555555444440002aaaaaaa80028282d544555555445555
  | 1, 11 => 0xa8a0a8a00000000155555555111111122222222002200225454505000000000aaaa000aaaaa000a0000444400004446828a8282828a8285555555501050105
  | 1, 12 => 0xa8a00000a8a000004444444554455446aaaa020000000004444444444444455aa88aaaa0000000141414140000141420202828202028280000000055005000
  | 1, 13 => 0xa000a0a0a000a0a04445414044454142aaa82802aaa8280555055505550555000000000aa00aaab1001111000000002a802a802a802a000105050501050505
  | 1, 14 => 0x8800aaaa8800aaaa00000001514151408082828080828284455445500000000aaaaaaaa22aa22ab5401544400000002a802a80000002805500540055005400
  | 1, 15 => 0xaaa0a0a15550000155500002222222200000202550055015500550100000a0a02020a0a1414141400001416aaaaaaa80002aaad555554400000000
  | 2, 0 => 0xaa22aa00222200015555555445540000280028282800282d500550500000505aaaaaaaa22222021555555540000455682aa82aa82aa82ad450505054505050
  | 2, 1 => 0x222222002222235401000154010002aaa8008aaaa8008d555111155551111aaaaa2a2aaaaa2a20000000151514142aaa80002aa200005500550055004400
  | 2, 2 => 0xaaaaaaaa00000022000000015511540000000002aaa2aaa5555555500000500aaa8aaa8000000000154015401541556a802a80088000005555550011111100
  | 2, 3 => 0x22aa000022aa000155554001555540000002aa800002aa85544554455440000000000008888808000000001555510028282828280028285555400055554000
  | 2, 4 => 0xa0a0a000a0a0a15555414001540142aaa282800000000555555550001000100020a0a00020a0a0154055401540556aaaaaaa808080001111111111111100
  | 2, 5 => 0xaaaaaa895555111001540112aaaa200000000005555555511111515a080a0a0a080a0a15401551154015512222222a8000002ac455444400550000
  | 2, 6 => 0xaaaaaaaaa8a8a8a80000000000015556aaa2aaa2aaa2aaa5555555500005500aaaaaaaa00aa008800015510000155122002aaa800000004444444000000000
  | 2, 7 => 0xa0a0aaa0a0a0aaa15555555555415542aa82a282aa82a280000000000110011aaaaaaaaaaaaaaa155540111555401100000000002a802a9110111011101110
  | 2, 8 => 0xaaaaaaaaaa00aa015555555511100002aaaaaaaaaaaa222440000004400000000000000222222234141555541415556aaa80002a8000005555555550505050
  | 2, 9 => 0xa8a0a8a0a8a0a8a15401540000015402aaa2a802aaa2a805511000055110000aaaaaaaaaaaaa0a15555555511115556aaaaaaaaaa200004444004444440044
  | 2, 10 => 0xaaaa00002222000145414541454145400002aaa80002a80444455444444554402020202020202030111011101110112aaaaaaaaaaaaa800000545400005454
  | 2, 11 => 0xa8a8a8a8a8a800014141414151515152aaaa8282a8028005555555555555544888a888a888a888b5401540155115512aaaa2222aa222225050505550505055
  | 2, 12 => 0x20002000200035555555555115512aaa8000222200000000000000000055aaaaaaaaaaa0a0a1111111111001100002a002a002a002a5151515151515151
  | 2, 13 => 0xa0a0a0a0a0a0aaaa4400000044000002aaaaaaa800280028101000001010000aa88aa88aa88888800000000000014162202220222022205454545454545050
  | 2, 14 => 0xa000aa00a000aa015555555555515552aaaaa002aaaaa004455000044550000aaa8a8a8aaa8a8a95555555510011002aa22aa22aa22a805555000055554444
  | 2, 15 => 0x808000008095555555541415556aa822202aa8222055555555444440400000000000aa00015555555551514142a2a2aaaaa2a2aaad054505450545054
  | 3, 0 => 0xaaaaaaaaaaaa88000000000000140016aaaaaaaaa282a285555555555445500aaaaaaaaaa0000015001500150015002828a828a828a828d550555555505555
  | 3, 1 => 0x8800000088011001111110011112aaaaaaa2aaaaaaa0000001100000011aaaaaaaaaaa000015541554151415142aaaaa802aaaa2000105010501050105
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x181c0c1d401870361a4040341c0f40c814041840b8142c15402828080f40404c220f4018200e1440404c2411401028200f40402c1a0e4018201a0c40282c14044048200e06401814080040180802004
  | 4, 0, 1 => 0x2828082c40401c222c401814561a4040a80e064018200a2941409c34264018140425402890260a40c8140423401820440e4018203421401814142040186c34004028583e1a40186c140640186c141e4
  | 4, 0, 2 => 0x18201a0e4018141404402828641a40182026114018200a044040345e0e4018081410418814142940182004104028285e0440404c5e114010285e104040341c2c402808602f401820222e4028285a0e4
  | 4, 0, 3 => 0x182852264018202606402828083c4018201c3b41d008141040184c14014018201a394028083e184040a0261140182026384028a0343740d828342f4018d8141041a86c141a40182802344028085e334
  | 4, 0, 4 => 0x40a81a0e402808343e41e8141404401828082640181452004018341c1d4
  | 5, 0, 0 => 0x278200a020d2938100501069412050507868a0501068004d502808144a162814040a0f131406052186896a030102894495019200a020f280c100523919406080291468a0322014861851a814040a21280c100501051482050506880a031f834140e5
  | 5, 0, 1 => 0x1814140e2f2910ba0521869412050501868a5c010684c5b5018200a5a0d2814040a03131406590e01c3ca0302808305850180814112ba8200a020c15940a022a8683aa0521950141e50294c343407a80c0a430d075406520d000a2a050114034005
  | 5, 0, 2 => 0x280814182b2814040a210bd406590e01c0ca03068281c265018200a651ca80c10050119140a280986800a4f02808141a5028a0141a31a814a00a0f0d140a62070001ea611f8081411502808301d07a8e8040a088994c0050506868a030297c3c345
  | 5, 0, 3 => 0x19b8041a132814141a1a1b54d8050106800a6c040143c34501814d60a232820d4021406940a02178e000a6902808141a502808141e342808141a338994b2081401c34a08218685e26502998040a0d280c0a020f075406080690c34a080280850155
  | 5, 0, 4 => 0x18201a020f280c0a021806946a050506868a020d0b00026501820041a392820540d010694860a0d0bc4ca03040148e1e501814861a38a90410050106140a0205018d0a05010a014155018281c7013280c0a6f0700140605010183aa030401404235
  | 5, 0, 5 => 0x18200a6b0f28200a02250bd482050102830a05010a0347651f808220007a8fc740a088d1412050d00068a030401404425040a80a430c29d4100521869438020d0bc4ca03040088c2653a1cc040a0d28f4040a0d0994d8050507868a08010bc3c265
  | 5, 0, 6 => 0x1814dc0d07293810050d0d14060802868fca03028081442515014860a0c280c147d3e0994067b050184ca030291c14065028283c3426280c144a1a12540a282f868a2a02050684c7a50181438430c281404183c8754f00501028eea030102834105
  | 5, 0, 7 => 0x4008302607a80c10130d0454120501028eea05140283c84502a0c0e0a0f2814045f0d03d40a020520834a0802859021a501814d60a0f280cb2070f001406081f8080ca02050bc0c265018140480002814040a250bd40608218684ca053f80834765
  | 5, 0, 8 => 0x1501434340eaa3010050d1c54060802a2c1ca6c010780026504228041a07a80c10050b079406080299068a030401404895019640e0600293c0a0a0d0d1406054421c34a440290c342f504014348607a9380a0a0d0d14040a0d0990aa08150142c1a5
  | 5, 0, 9 => 0x1e814140e3829b00a1a000d1454050b02834a9002808148f501028302607a808501a1307540a02470683aa030e008342652c81c141a46a8142c280d075406050f0d03aa03040083c26502859020a0d281450070d16d40a0b010683aa030282834045
  | 5, 0, 10 => 0x1a580a020d2820160d0106940608451881ca9302808a61a5208200a181a280c0a160d25542e05010543aa8c02828347154a014042f0c280c100203099406050b0283ca0302828c8345018200a231a280c0a0205225526050106924a0348808148f5
  | 5, 0, 11 => 0x40083079132821386a010694d80501028eea034d808342652081414181a281434001a13140602050184ca3f1401c141150401404184d280c0a0a118d140608068681ca0302809321a53a1cc141a1a28200a9821869474050986800a9704014041a5
  | 5, 0, 12 => 0x508200a020d28146c0a0d0bd4d80501068b6aa00401404185310281c2c132814144a178d1406050510868a3f01028224d501814dc430d28153e02050694060802a7834a030511868265018fc260a1c280c8805218694142f0f0d04ca03028093a1d5
  | 5, 0, 13 => 0x2808341d07aa980a020506941005010611aaa501028342652c81c141e07a80c1005219194041a16098b6a0302a9030345018153c0a0d28200a43178794060551a8800a080281c342c5019640e530d2814be1a1a03d4100501018cea0205060f2265
  | 5, 0, 14 => 0x290c142f0f280c0a13088014d805012ac3ca59038280c0f5018200a130c28d40e0a0d2a9406085480834a030407868265048140e0a0f2a840a02050694100b010684ca0304009501a5040a8343413280c0a6e010794040a538684ca3f1404c14115
  | 5, 0, 15 => 0x4034041a07a81438021787940605010695ea2a05068682651e814040a0f28240a070501940a020f8683aa03029881404501814860a232820048e0d09940605012b83aa05010b03c00501870343413280c0a47052b54060802ab034a03028280c515
  | 5, 1, 0 => 0x1815321a1a280c0a020d0cd4342f000d04ca0304015660e54b8200a1a1a2808942f0009942e05010603aa4104014041a501814260a0c280cf61a002c956205010683aa030287004465018283c34132814a0070507940605310383aa0302ac034345
  | 5, 1, 1 => 0x360083c262da808500a2512540608012744ca03041881a0e50401538020c280c100521879474050104400a07050685eaa5040e80a020c280c0a0d0503140a02558685ea4102ad4141a5018280c341328200a430c03d568050102834a030401430715
  | 5, 1, 2 => 0x282c1a0a07280c0a025c06940a02050790aa030282818705018200a1a172890040a0d09940a43050601ea051410c341d501a280e0a0f280c0a0a0c1c540608029ad5ca055b808141e50280834790eaad810050107940605598281ca03028341c005
  | 5, 1, 3 => 0x181404ab322815740a0d0d14000305068428080280850645018148e1a2da8200a160d03d406052382972a03029ac14ae50180814ad13280c7e02088754060507000e0a034501c14065310285e0e1328200a1a1a15940602052744ca030280830925
  | 5, 1, 4 => 0x282c140e38280c10a80d0d1406085e86868a3d028083400502808141e5e282054050101940a02140783aa053702c041a502868681d07a80c10070d2a9410020d0981eaa60282834345018200a025da80cb21305045406050e0083ca034a01430345
  | 5, 1, 5 => 0x280834003d2814260a0883d47a050507868a030382834aa501814040a5da80c0a025586940608012b84ca05010a01464502858141a07a8200a021408d406050e0080ca080290c307950284c240a08a814141a1a15940a0a0319c68a2805068a2265
  | 5, 1, 6 => 0x3d82834b207a8200a130d0bd568050506868a8e05068682650180814ae1328fc74130504548202050784ca05010297c1a5040a00e1a08a90410050d0d14063f2382822a05218283079501820c40e13280c6c0a0f0994d805098283ca0b0506868265
  | 5, 1, 7 => 0x180814b9132820041a3c8994060551828faa030291c14c3501308141a132814040a6084540a020d0010aa080282c861a501988140e13280d800501061406bf0280834a0301028ee2652c82410070d29ec500a0f0994068a0386800a030382884aa5
  | 5, 1, 8 => 0x1410c141a1328200a020d32d594050102834a030294c3034564814045f0d281450070d1d94040a0d1e44ca080282c041e50181404c80ea80c10050d31d4102a0287868a0302b1814a2502834140e07a80c041a6289941028218684ca030282988345
  | 5, 1, 9 => 0x363340a020f287004280d0994040a0d09998a03012ac3c2650d0bc68262da814140e3803d41002140784ca0802808348d504068682607a8200a02470794044a17898b6a03028703c34501a500a0211a814dc020d03d5925205068a2a033d869645b5
  | 5, 1, 10 => 0x1814dc620728145e1e000d1406055586868ad204014041a5208083400132814040a0d32d406080284c34ad102808141a501b40140e13282004cf0d099410052a0690ca6c0280814ce5018200a434ea80c0a0a0d31d406050101800a2a028283c345
  | 5, 1, 11 => 0x40640a020d29b0b207050695a4050102834a1702808341d5010a01406132904141e1a09940a62070b000a0815014049d501b50260a08a80814cf0d09940605218293aa02050684cd350000c0a0a14a0200a24010794387f010684ca030291800345
  | 5, 1, 12 => 0x4014042f08ab780a0a6e8d140a536e06868a050530422345018200ab507280c10db01069412080280830a02050bc22da50181404d90d2b600a0205069410051401c30a035f814343450181404d70d28f40a62050395ac02050784ca0304354041a5
  | 5, 1, 13 => 0x64814be1a1a2814500a0f145406d4068281ca0302808349250180894e124aa8010050d0d140607050184ca05010bc3c5b5018200e110728141411160d14100521869c0a051401c14185018200a43572809be0a0d099432050102834a032201c14065
  | 5, 1, 14 => 0x18200a18432814160a0f0d1406050300068a037106868265040a80a62072808141e1323540605010543aa6104014041a501814141a10a814c40a07215406590382900a0802868688d504014040607a82004285e869406050b10c34a030290c14ae5
  | 5, 1, 15 => 0x1814260a25285c10050b06940a240106800a0505069cc345043940a020c280c0a020539140a530d0bc68a6102808141a5360200a020c2b48040a0f09940a8e0507868a03042280418502808142c47a8200a430d1e55c602050684ca0335008341d5
  | 5, 2, 0 => 0x401450430f280c1005748694060501069d0a0304009ce1a5029885e0e00282114020d0b140605050101ca030506908aa569014141a1a285c0a1a1a07542e08010684ca032c86c141a501814440a07280c103f21845414cf0d0d04ca030282830865
  | 5, 2, 1 => 0x28a0860a0f280c0a020316d40a280d000a2a050102834eb501808141008a820543f01045410051784468a3a010283c2650102834ea13280c7e43050454103a0286868a1702858141a520afc0a020d2814480a0f0d1410050106098a03028095a005
  | 5, 2, 2 => 0x1809de1e132814044a17b8540605013883ca05058680034501814041a772814040a0f331406050d24868a0376808341d501bb0861a1329ecb80a0d2c94041a000991aa0802878680f5018200a62062904041a1316d474050102894a0501028304c5
  | 5, 2, 3 => 0x28280c3407a80c0a1605055406057786868a05010a1561a504014c40b07280c0a023b80140a02788683aa61010283c265018142a340ea80c10020a8994501a000d04ca3f010bc22005018200af00f28200a0217a3d406130d0004ca03040142c155
  | 5, 2, 4 => 0x10bc22001329740a020d0755e6080280834a0501068581d51d0083400132a0c040a0f09940602138684ca051b3c8141a504014049d07a80c0a025c80159202050684ca030401c3406530814141a1a280c0af0050794060a088d1b4a05010285e8f5
  | 5, 2, 5 => 0x20814141a38a8200a020d135406020d3d44ca000180814104018216a070d280c0a1a708d14041e000981ea5c050686826504015e81a1a290410050d1c5406020d1d84ca7802808141a5018143c342da82114020d0bd406050e01c0ca03013843c265
  | 5, 2, 6 => 0x4014c40e07ab580a020f001482050114c34a0501028344d50280850060029040a1e000d1406050130c00a1309028342650b8200a430d2be0040a0d0994060801069eea7b050685826501820a41a28a814040a0d3d9410050114034a3a028d8141a5
  | 5, 2, 7 => 0xb8200a020f280006050501101005010bc70a0501028ee0f50182114020d2be40a470506942e052182834a0503828222c50181430340ea8000608098450040a0d3744ca13050684c0f50185834260ea9b00a020f075410051404c34a03040142c185
  | 5, 2, 8 => 0x1815f80a0d2814041a17875406087f00834a1702808141e504014041a7ea9640e0a178794041a1316d1aa5d04008342650e0a00e1a132820041a160994100514068e2a052f8685e345018200afc0d280c0a16050614060501069f6a0301069f4265
  | 5, 2, 9 => 0x1814c40e2da9640a0a6086940602800684ca055a828344c50114c342607a974040a0d09940a2805068e2a09010283c2651406868262da8000608068390103f010441ea28038283c265048200a1a1a280c261a1316d40a1c01069fea6c0291c141e5
  | 5, 2, 10 => 0x280850150ea8200a4317861410058200834a0302808c81d5040a8d4020d2c0c100501079406590401c3ca02778684c0f501140141e132c080a02050695a4050107800a09010280c26502808501a4928201a020d0bd4060505078c6a0302c0434715
  | 5, 2, 11 => 0x2c10040a0d280c10181a099406050108c3ab0302808141e5019640e0a0f28160e02050794d808010784cb0602808141a50181414111728085e111316d406590401c0ca026e0283426520814a61a1a280c0a5f0d0d1474020d098b6a030286a0a345
  | 5, 2, 12 => 0x2868685b07a80c14181a099406080982822a6c010283c265018fc04112da80cb207050194d8080286868a350102834265010784c5b07a80c0a0a0f1014b2070d0bc00a0304424041a501821141a1a280c0b080507940a43050bc30a05068281c2c5
  | 5, 2, 13 => 0x190c34260ea828342c1a099406080290c30a02050784c4c504014343426280e1802051294060205041b4a6c028283434501c2c0a02322820041a17899406080680834a081d014261a502808141a852829821a1a09940a0214078b6a050503858705
  | 5, 2, 14 => 0x18200aa35128200a430d0b140608011904ca4f01028342653a8200a020d2938040a0d099454050b0683aac90280834005018201a0a07280c0a0a0743d406050102820a03238288c265018200b0e0c280c110d0106940a13050bc22a050b204341d5
  | 5, 2, 15 => 0x3d8a00e0a0d280c040a32099406080108c4ca610284c141a50184c14116d280c0a0a400d1406080285834a4102808be1a564814141e1a281404280c0754063f7802822a03028700418502a0c041e00280c041e1307562005010283ca2a010684c1d5
  | 5, 3, 0 => 0x28285e0e382820044a1789940a6e010685ea0501444141e501814260a08a80c107b0d2c940602050684ca030102846265018142c0a0d280c7e021c00140a02053043ca05068285e0e50287050070f28200a021607940a0a0d0d0d0a030401426115
  | 5, 3, 1 => 0x40a80a181a280c141a3f0994106a010681ea03040143512502829821a3e2814041a0e95940659038295aa0509868000f5018200a0d072808144a178994060229845b4a030102884265040e80a0208a81426120d0014740205045b4a0267869c2265
  | 5, 3, 2 => 0x20814041a0ea814041a3b03d406470d0004ca09028083c00501814140e38281450070f001454050506068a03029b8041a527014147d3e28f410050106941005140690ca08028091c185018200a0e382814040a0f1b540605068281cb130102834265
  | 5, 3, 3 => 0x4014041a42a80c05190d09940644218684ca03042280e1a50182230430d281404500f00140a0a1607868a2a0290c341d58b814040a0d28200a020d1e947a050102834a05010283516501964141e42280cb207051dd40a020506a2ab1404014041a5
  | 5, 3, 4 => 0x36014041e00280c10020d4754540501028c8a020d0983a0f5040a80a0211a814040a0d21546a050106800a050b0683a0f5018148e0a622974100501275406058e0281ca08010684c56502adc040a0d28200a020d46d4102a02808c8a0501028351a5
  | 5, 3, 5 => 0x181486a40c28200a2f0f0d148208010684ca051401ca61a52c8a00e0a0328e80a020523d40a020f00098a03010695e2650182114130d296450070507940ac10d00068a3f1d0082200503828342c132808141a1315940a282f86868a03044780e1a5
  | 5, 3, 6 => 0x4014303407a80c8e1a1316d41005010bd3aa05050bc0c34527014141e1a28a8860a0d099406050108cc8a030e10c342651f84c240a08a904040a0d09949c050106800a08029881c2c5040a8861a13280c10020d47d406052391800a6c0284c141a5
  | 5, 3, 7 => 0x2808942f0028142c280506940a022986898a030280884005018200a061a280c04ab0d09940a0a0c0d01ea0514068681d501814040a9028200a1614069406050982870a0304008343b5018200a1e1a280c141a1709940a020d0751aa030e0083c265
  | 5, 3, 8 => 0x18200a0256a9ec500a0d2c940a02178443aa08029885e0e536014041e2da80c100501275410050c1e468a3a02808341d50181434003f280c10050d4894060821af434a0802890041a50181414061a28145013050454882a0290c34b2102808141a5
  | 5, 3, 9 => 0x18200a620728224c050d0d1592050506880a03040140477501028342646a8091c0a0f099410054706868a0537494041a504008342646ac900a020506940a02051901ea03040097a1e520814040a2328200a023203d406054f0283ca030280835235
  | 5, 3, 10 => 0x281c342c002814040a94069406050102972a08010bc22265040e8041a13280c0a0a070ed64c050506868a0802bc0342f501868692713280c0a02051dd4060801068aea0501028840f5013bc342f13280c1005012e54065903868eca17010684c1d5
  | 5, 3, 11 => 0x1809de1a13280c0ad0050394100501069a6a050102a521a5019100a434ea80c0a160a87540a02250bcb6a020d0bdc226504014fe430d280c3c001a099416020d0004ca03040fc04115010285e111328e8040a0d099406b5050384ca032917c34515
  | 5, 3, 12 => 0x18142c180ea8283c341303d40662050304ca03014ac34265690200a020f2808942f70899406080280990a030386800aa51d008144a132a8010050107950602050684ca05098285e1e522014861a07aca8500a0d099540080290c34a03028083d275
  | 5, 3, 13 => 0x580834262da814040a0d4bd65c050102834a1704014041a52c8200e1a17a80c0a13050194c40b050384ca9402808307950422a5a020d2cb010050108d40a0a0d0bcc6a6c2c81c141e569014040a0f280d14020d07540662070004ca03860291e345
  | 5, 3, 14 => 0x18148e1a0ea8200a024ecc14c40a070981eaf92382834265018fc6c0a08a808141a13135404cf0d0004ca0705069540f546014040a0d280d140705045406054f02986a8c04014041a501814041e492bcc040a0d09942e050102834a030f0d04c5b5
  | 5, 3, 15 => 0x1814c40c0028200a022807965a02050684ca032c8283421502a0c141e1a280c0a020d3e9666050506868a03040083532501a281a0a07280cc40e1316d40605218603aa020506a6226501834041a0ea80c103f010e14040a178e04ca0304014c4395
  | 5, 4, 0 => 0x1e6050507868af3028083400501814c40a14a820548a0106940a620583800a03218283026502808a00a0f280c0a0a021c140a1e000d01ea030410c30265
  | 6, 0, 0 => 0x19640a02030018067b013bc3426601808260a0d09980005010283c4c502828342f088d180003010289449536014040a0d099a6803010283426601814040a250398d805010283c8f60000c7e02298454060802988040e601a28040a0d09980a020d098b60f60000cb20a0d2115d8021402834266
  | 6, 0, 1 => 0x2c814040a0d2358063f028081438602988040a1784580605010283538620814141a6e8d18060802a2c041863a00c1005011198740531008141a60000c0a430d0754070c01028342669b80c100501069806050506869366010a0141a1a09980a1c1401c141a600014141a160d140b3501028342f6
  | 6, 0, 2 => 0x9d80c1005010698004f02808141a501814c41a0700180a02050684c4c6001380a02050694060501068301d601814c40229869806941f8081411601ce80a0a0d0d1800030291c14465018fc0a020d07580a0a0d078680f601814041a004e580a62058083400602a70c402050698e8030506868266
  | 6, 0, 3 => 0x18167a020506980003028083c1d501815160205061806a30102834266018140500050698b205140283434602808141a17a3d80a62010283c0f6000a80a020d0754060501028353c6040140428218698060576008149d6019640a130506980a0229828340f60000c1005011914069404015e01a6
  | 6, 0, 4 => 0xc0a02051914069402bc0141a69d80c0a0205069800030401404235001b00a020d0014060205068182661f814042805045a7c0301028342660181c141a1a0998060802cd4041a601814386f01069806054f02835366019100a020d0758100576008340f6018200a1a088d18e80304014861a6
  | 6, 0, 5 => 0x1f8e80a1305069806050102835326028a0141a1a145806050506822346018fc0a47050698e8030290c141a6018fd6a020504580608290143434601814041a13075806050101c1446601814de0205079800591401c141a504014041a1a03d806020d03800266028080e0a178798820501028347c6
  | 6, 0, 6 => 0xa000c10050d0d18b205010285e11600014041a0013140605014fc141a66f00c10050d0d18060802828303460000c0a020508d406050112834e161f808141a178998e80304014041e6018200a43038699a805010a0141a62c8e80a02050698063f06808141a6001b00a0a0f0d14d80802808141e6
  | 6, 0, 7 => 0xc040a2309940a02140683c00600008142f0f0994065902808a61a6000200a1a178d1406080280834496a000c040a0f099800030291c141e5018200b41010698063f01068220066f00c040a0f0998060535028343463a00c0a1c010698060802809e01a62c8153802050698060802808348f6
  | 6, 0, 8 => 0x1814040a0d1798000501028942f5018200a430d075800030410c34265a39b00a0205069a8c030280834006a280c0a470506980608028083544601814040a0d23d80003028081442520814040a0f0d180608028083543601815d862050398102a028080e1a60280a840a0d0bd8b205010283c0f6
  | 6, 0, 9 => 0x1380a0a0d0d14060801068302660000c0a0a0d1f940b3589808141a60000c0a0252061406081f808342662080c1005010698063f0114c1411601834040a0d0998e80302808140662c814040a0303d86a050102834aa602988041a0003d806050506a90346018148e0a0d0999f203010684c5b6
  | 6, 0, 10 => 0x1814de020d0018065903a90141a6028080e1a1780180608028083c1d60000c10020f0995d89c0102834266a480c0a02050698e803028288c346040a80a020d07580008150083426501814041a1a16d8060521828341d60000c860a0d09966e0302828343460180834110009980a6f52808141a6
  | 6, 0, 11 => 0x18200a020519180602050683026601814f60a0d2a99f20301388342660181698020506980a7b2e008141a6a580c0a020d075806440400834266018fc0a1305045a940302808141a6018200a02a1069806050101c14066000200a0214061400030e0083426501808141a380998063f0102834266
  | 6, 0, 12 => 0x1910040a0d09980005010a01418501808141a4209980605010683a9560000c0a470d0015bc03010680026601814040a0f07580003010283c26520814141a1a1f180605a6808141a602808141a17aa980003040143434515014040a0d0758002a0102834265018223c052186980605010283c4b6
  | 6, 0, 13 => 0x18200a020508d8820501028341162c814041a0003d80a021453c141a601028340e1303d8063f0102822346a380c0a020d0758068a02808141e600008342f00099406059a828343460180a9c0a0d0998060537828340e602bb004280507981005010a0340e601b500a130506980aec05068680f6
  | 6, 0, 14 => 0x1808141e13125806050506aa434601814dc0d0106987e3a028081411601a280a0205019aa2032c81c141a6018200a020d0e580a02140283c34602808141a17b6980602050791e266018140e0a0d1f1a8a030102834266018140413050798820501068003460000c040a03099406050102835506
  | 6, 0, 15 => 0xa01040a020506980605050686849601814040a2512580605050691e346018200a020d0e18063f02808a6116018200a020d2a9806050102aa81a601808141aa98998e803028283c346a580c1005358698070b04014041e60000c88052186940605010283cce6018200aa301079a96030291c141a6
  | 6, 1, 0 => 0x18140e0a0f0d1806050102834aa601814141a1a50d80608028094818601808141a135558000302a78141a5a580c0a6b05069806020d0384c5b62080c10050d0d18040a0d0bc4cb26018200a8b01069800080280834565018200a070d0399a83a02808141a604014141a178d18067b050684cb26
  | 6, 1, 1 => 0x28a0141a1a1f180659038283406601814040e0f0018040a0d0444c0f6018151602050698063f0102894266010a00e0a0d0998000503828342c500014040a0d15940005010280c6750401404280d0458060501558141e61e814040a0d1c180003040097a1a501820860a0d09980005010683a0f5
  | 6, 1, 2 => 0x18fc0a0205119806050104c340060002c040a0d0994060501028346363a00c0a02052b58102a0102834266029bc040a0d03d8d805ab808141e62c82410050106980602a10283c26601a280a020d001806050102884aa601814041e51001a9603040083426636008141a0f0998063f0506868266
  | 6, 1, 3 => 0x91c0a0d099406081f814861a62c81450070506980659040080e1a601814055805069a9603010283426601816840a0d0d181005010a01418601870040a0d0998060a0d2106826601c300a020d00180a0214068003460010410050106940608010684cb260000c141e1a09940608010283c266
  | 6, 1, 4 => 0x18fc0a430506980b5a01028348d60000c1005218794070c028283c3460180834111316d8004102808141a501808141a132c98000815014861a501d640a02050698d80531008141a6018200a430d0618820505068223463a00c0a1a000d180a6a010a0141a6a380c10020d099806020d0004c496
  | 6, 1, 5 => 0xa80a43050694e8030280814ae601814040a0d1018102a0280834186018207e050107980605218283418602808142f0f099a8a03028081446601814040aad8698060506808141e60181546020d001810050101c340f6040a87e05010698064404014861a60000c0a1c21869406050102834726
  | 6, 1, 6 => 0x18200a020d1618543f02808141a6019100a430506980605518283c34602bb138020507980608ae814041a6018200a430d0998000815014041e50000c0a4305079680410282834346ae00c0a02050698060501068180066f1040a0a0d0d180a6201028344c6018200a020c079806050386800346
  | 6, 1, 7 => 0x4014041a0e83d80008010684c0f501814045f0d1458064404014041e66900c0a02050698060505068703460b80c0a020d0758000302870041e501814141a1a2a980605010283c706018fc0a0205079806050157c141a6220205405010699bc03010684c5b60280abc0a0d2358e80302988140e6
  | 6, 1, 8 => 0x361640a02050698060501028345866f00c0a020f0018d80501290141e6040a80a020d099800030d0006826501828fa1a1a09981005010283456601814860a0d0998002a02808141e501808141e1336987e05010685e0063a00c0a02052e580605050303c3460000c0a0a0d0b9400020d0bc4c5b5
  | 6, 1, 9 => 0x1821d86a010698060505068686360401404a40d0bd806050506868da6018200ab30106980602b0028342660000c0e0a0d2a940a02050683a0f60181438020d09980005010bc3c005019100a02050798000302809561a501814c4020d07580a0205068960f6220a80a020506980608028083c266
  | 6, 1, 10 => 0x2c8240a0a0d0d1806050b008341d62c814040a0d13180605010283c266019100a0205019806050101c345b60010410050d0d1454050102834266a280c0a0205079ac60302870041a645014040a0d03d80608028083562601808141a1347580605ab808141a601814141a1a58580a0205079440f6
  | 6, 1, 11 => 0xa000c0a13050699bc030284c141a664814040a0d0d1800050114db81a5001040a0a0d0d14820802808141a601814040a0309980003310281c2650102834262483d8040a250685e26602808342f000998060559808141a6018141a020d0018e8031f8081411601965d807050698060831034041a6
  | 6, 1, 12 => 0x1814041a08a49806050506868406019640a02052018060501068007063a00c0a020530d800590481c141a531008141a178998000509828342f52781404a405069a960304014861a602808500a0d23d80a0b06808141a6018200a1c2186980605010283564601a280a6205039806053111c141a6
  | 6, 1, 13 => 0x1814041a00211806050507868706018fc0a0a0f0d1a8e0304014861a60282c040a0d1c187e0505808141a602a70d402050698060501028fa1e6a580c0a43050698076501028342662c814040a0d1a1800a004014041a53080c0a02050698063f0101c14116040a80a43050698060506828340e6
  | 6, 1, 14 => 0xc0a0203001400030138834265040a80a020507987e02140283426602808340e0003d80605050681c70601814040a0d59d806020d098b6496000200a020d235406052f86868516018167a1305069acc0304014041a6018200a430d219a960304014041e601820044a0d099806022382834266
  | 6, 1, 15 => 0xa580c0a02050798060205128342660181438020507980008028a0343450181405600d54d806050114d0e1a6a000c0a022986980608028083446601820c4020d09980605010791e0060000c10050986941005010685e1e6a280c0a020d00180542050684c0f6018200a025e8698000505808141e5
  | 6, 2, 0 => 0x18200a020d5a9800030284c141a50000814cf0d09940608028083569601964103f0106980a0b01028342660181404a8050699280802808342f6018200aec0106180a7b01028342f60001404530d0bd40002140283c2650002834341303d41002050684c0f600014048e0507940605015a014466
  | 6, 2, 1 => 0x14480205079406080280a021a64a014040a0d0bd80605b5808141a6000200a430d03d40a02470283426601814147d0d1f180608028083034602808141a6e8d1aa20304014041a60181404ab05069800d202808141a50005c0a020d0754060554808141a601988040a0d099806050507868266
  | 6, 2, 2 => 0x1f814041205069800030d0d04c5b504014041a0c03d8060501028303460280850070d0019a40501028348f6000200a9c0106940008028085e115040fc0a020d03d8060501028356c601814040a0d5a980a0d01028340f6018158c020506980a0247028355360002074050106940608028083c646
  | 6, 2, 3 => 0x1438020d03d40003028083492502808141a3803d80605298682234602808a6dc050698060802808341e6018200a02b007980008028083c0f50000c0ab50503940605010283c64602cd538020506980605050441c346018fc0a1a000d180608029ec041a600014860a0d03d40a020d044000f6
  | 6, 2, 4 => 0x4014041a1303d80605010283d6e60000c0a020a8754063f098283426601809480a0f0998069404014041a6018200a020d019806d0010283426602ad4040a0d0bd806053d808141a6018200aa40d0d1ada0302808141a60000c0a02298694060531034140e60000c0a1e000d14880802808340f6
  | 6, 2, 5 => 0x4014040a0d235806055181c141e6b300c0a0a0d0d180005010280c0f501828941a1a09980605015bc141a601814c40a071c1806050d00068266018fc0a6205039806050106800b2601814040a47a89806050111c1446622014040a0d03d8060537188041a601814040a0723d80a020d0bc4c5b6
  | 6, 2, 6 => 0xb8200a020d07580605050688c3460182114020d039806620506868266018200a13050698060205068a226601815500a0d0d1806055e8283434604014041a0c1e58063f02808345b61e814c40205069806050382834aa602bb0040a0d1b580a02050791e0f6b8014040a0d2358006102808141a5
  | 6, 2, 7 => 0x182004070d0458100576008342f60b814040a0d075ae40304014041a601814c40a07099806050506ad234601816e2020511980a62010285e1e60000c0a020f16d40a0229828342f6010a0141a132c98d80576008141e6a380c0a0a0f0d187e3a0102834266018200ab501069810051402834346
  | 6, 2, 8 => 0x2988040a0d2158040a0d038582660181415740d0d180608028683c34604014041a178d18003a028283434501814c402055a58100521828340f601b501a020506980605b9870041a601814fa1a000d1806590282834516018200a6221869806055a808141a636014040a0f0d180a280382834116
  | 6, 2, 9 => 0x1816c00a0f0d180608028082a1d600014141e1a03d41005010283c0f60000c0a620503140659050686826601dd40a02050698060802988041e601814f60a0d0d18060802808a61a6040a80a620106980607050684cb2601814c4430506987e05010a0141e600014142f088d141005010285e116
  | 6, 2, 10 => 0x181405780506980005010285e8f501814c4020507989c050102834346018fc040a088998540531008141a62c814040a178798060501388342660000c0a620700140602055dc3426601814260a0d369aec0302808141a601814040a0d249a8e030280814ad6018fc0af00506980605050683c346
  | 6, 2, 11 => 0x1d014040a0d369806590290c141a601816ca020d00180a020533c3426601b50040a0d09980605310081406601814041a070758b205010285e06600014c40b0503940a02140283c2660282834341303d80a62010685e0060196410052186980605010282a1d67c80c10020d0998820501290141a6
  | 6, 2, 12 => 0x1b000a020506980608028080e18601814044a0d0018065904014040660181434341316d8060501069645b60000c7e02088014065902870041a602808141a0893187e05010a034006003cc0a0205069406020d0780026601964100501079806c004014041a6019ec041a00099806050111c34006
  | 6, 2, 13 => 0x1a5004bd05069810053102c041a601028342f07099804a4050684c0f6018200a020d2b98064402808861a6018148e0a0d4d98d803010283c26602bb0141a178d1806db02808141a6019ec141a070998065902808141e60001414f40d0d140005010a03c0050001434001a03d4063f0284c141e6
  | 6, 2, 14 => 0xc108a010696f40302808141a6018153c020506980428051283426620814040a0d07980605015e4141a6018140e0a088398060205068f82660000ca40a0d1454d803028283434601814041a088758000501140141a50181404070506180659028081406600014040a0d1354e8032382834266
  | 6, 2, 15 => 0x7c80c141a1a09980005010685e1d500014040a178e140602a782834266be00c100501061a800302808341d601bb0040a0f09980608010681c266018200aec0d0d18e8f902808141a60001450130506940005310281c0f5a380c7e020504580a02142f4141a601814c40a0f0d18060501028357b6
  | 6, 3, 0 => 0x181404e7050698000324014041a501028341e1303d8d80501028348f60181404ab0d0799140501028342c6029bc040a0d0bd806051b008141a63d808141a1303d8e86c02808141e6000200a432a06940002050685826501808141a070998063f028283463601816fa0205069806020507868266
  | 6, 3, 1 => 0x1814041a00145806591f81c141a62c814048e0506980a0205128340f602809480a0d2359280802808501a602809488e05079afc03010283426604014c4020d03d8000521950141a5029ec04280506980005010a0a61a5000fc040a0883d68c0304014041a6000240a0a0d0d14060802808861e6
  | 6, 3, 2 => 0x2988160a0d0d18e8030291c144660000c0a020d0754067b010684c5b64a014042805069800032c81c141e5028a1480a0d0d18060a0d0d0f82660181426a4050698060801068222660181404430507987e3a02808340060000c0a5f0d0d14063f02c20141a601814c41a000d18063f35008141a6
  | 6, 3, 3 => 0x1e00040a0d0998066a010283426601821140205069a8a0302c20141a6a000c10020d09980003040148e1a501814044a0d16d8006c010283c2657c80c0a0205079800032c81c1406501808141a08899806020d0784c5b601b500a02050798060544008141a6018200a020d5fd806050507868516
  | 6, 3, 4 => 0x1814c4020d16d87e0509848141a6208200a020d0d180605038283406602809480a17845928a004014041a67c0fc0a0205069b06030102834266001b00a0a0d0d140602c10283426604014041a1787580008010685e265018140581050698000304034041a5018080e0a0d2a980a020d03858006
  | 6, 3, 5 => 0x45014040a0d0bd8000505068684c54a2800a0205069806050114d7a1a6018fc0a020880180662010281c26602808141a178758003a0284c141a50000c1005358697080302808141a602808141a1792d8820576008141a60181404a429869800030401486185019640a1a000d18060a0d03868266
  | 6, 3, 6 => 0x19101005010618064802808141a601b500a020d0018063f3100814116018156a070506980a28050683c34601814040a0d6198060509828341e60000c0a6b050694100521950141a61e80c0a0205069806080290c340e60000c0a43050614063f0506822346018200a0203869b0a0302808141a6
  | 6, 3, 7 => 0x6a014160205069806050102834f76018200a02070798060802808341d60000c10020d0994000302a8c14a25019480a0a0d1458102a02808340e60298804280507980a021414c141a602808141a2883d9f2030280834006018200a020d12d80003040142c1a5a300c0a0a0d0d18060501508341d6
  | 6, 3, 8 => 0x1814de0a0d0d1806050e008347660180a7e0a0d0998070c0102834da60000c0a1605069400050114c5e11501cd4040a0d09980602050684d3260182834111a09987e0501028342c60182114050106980644028081418601814be0a0d0d1806050153c141e6018200a020f2898e80302828347e6
  | 6, 3, 9 => 0x1814041a001f18060501028350f600008144a17899406080291c141a66f00c141a1a09980542050685e2663a00c0a470d0019283a02808141a602808342f0700180652050686826601a280a02050698d803028083c00601814040a0f289af80304014041a601822180501069800030284c14115
  | 6, 3, 10 => 0xc380c0a0205069806080290c14186000e80a020504540602050684d436018200a070d0d1806057f008141a6018200a020a8698b205010a0141e62c814141a1a03d8070b04014041a6018200aa3010698061c0101c3426602808141a1609981002050685e266018200a020d1c58060806808141a6
  | 6, 3, 11 => 0x2080c040a0d09980ab5010285e11601814040a0a8698d83f02808141e601814040a0d1c58b205010a0140660181438020d0458000302834140e501814141e1a1f180608029ac141a61f814040a0883da800304014861a601808141aa20999bc0304014861a601814040a3e9c18060802808340c6
  | 6, 3, 12 => 0x19480a020507980aec01028348d66f00c0a1c010698060501068013666f00c100501079806590281c141e60000c0a0a071c15a80501028340f601814041e000d19bc030290c141a60000c0a6e010694103f02808342f602834040a0d0bd8f65c0102834266a500c040a0d099806080150834266
  | 6, 3, 13 => 0x4014041a178998060802834041a60181612020506980aec140283434602808141a1a235806d402988140e6028a00ea405069806057604c141a601814140e0f0d18d805010283c26602808341e0003d8e803010680026602808141a179c18060802858141a6000f40a02050694d805ab808141a6
  | 6, 3, 14 => 0x14040a0d21540608028083418601808141a132a98e84102808141a6018200a020d1c1806081f814041a6018141a0205069800034501c141a5018283434131258100576270041a69b80c0a02050799f20302808345b60000c100521869406059a808156960180815540d0998000501028347a5
  | 6, 3, 15 => 0x181404530d0d180a02a7828340f602bb0040a0f03d81005010681c0f602808142f088d19f20302809c41a627814040a0d54d8070d02808141a601814040a0d1c1806d41f8081411601815d8022986980607050681c26601814040a0d6218006c028083c00501808144a0d04580a02050685f536
  | 6, 4, 0 => 0x401404280386980a02051285e266018fc260a0d04580005310281c2c501e240a0205069806058e008141a600014142f0f0d140605a0808141e601814c54f0503980041010283426501814040a0f23da8003028283c34601814dc0205069806080280834266018200a020f23d804280506822266
  | 6, 4, 1 => 0x29a8040a0d03d80605c5008141a6019480a1a000d180b3505808141a60191010050d0d1800030287034345018fc0a020512980003040143c345018200a430d0e58e803010684c5b6000200a0b010694065935008141a6018143411000d18060501290341d601814041a0716d9f00531008141a6
  | 6, 4, 2 => 0x280a9edf0506980a6201028342c60000c100501275406050106a88006a380c0ab505069806020506ac4266a280c0a0a0d0d180a02140283ca260000c0a0a030d140608028083486601808144a0d1258060523a90141a601814de13050698064402828343466f00c0a1a000d180003028283c345
  | 6, 4, 3 => 0x6b00c0a020507980608012903426601a280a070506988203028283c3460000c0a02052b57160302808141a600014c40a178394000302808149d501814041a0f075a800302988140e6018fc041a000998000512008141a52080c0a020d0018d80501140141a601814e60a0d0d19ac05010283ca26
  | 6, 4, 4 => 0x151c0a0d0d1406050e02834346a000c7e02050458d80531008141e6018200a0a0f0d18000304014c40e52e9640a02050698060523828341e62c8240a020507999205050686851600008141a132356cc03010283426602cd4040a0d03d8063f028d8141a60282834111a03d80605015a0141a6
  | 6, 4, 5 => 0x18200a02052758103f02808501a601814040a0d47d80608010683c266000e8040a0d0995a40302808141e6000200a2821869400030280814b95018140e1a0700180008028083479501814041a002a98000302988140e50000c0a02051dd4100531008342f6018166a6205039806055181c141a6
  | 6, 4, 6 => 0xb80c0a02050698060802988041a60000c04ef0d09940a02a1028340f60000c7e020504540602050683c2660180ac00a0f09982e0304014041a6361640a0205079800051410c141a56a3e00a020506986a5902808141a60401404280d06180003040fc0411500008142f0889947e02050684c0f6
  | 6, 4, 7 => 0x2c4cc402050699d802050685e266b900c040a0d099800020d0004c0f501e341005010698102a02809481a602808141a5503d806b50102834266018200a620503980a02140283c8f601814040a0d6318060501028343b60181404a405119800050102834d35018fc041a1316d80605b002834346
  | 6, 4, 8 => 0x1640e0a0d0bd4102a02808341e601808141ac7099a80030280a9e1a6018158c02050798001704014041a5a280c0a1305069800d202808141e501814144a0d0d1806050106ac4006018207e02050458040a0d0bc6826601e340a02050698060568008141a6019ec141a1a099810051410c141a6
  | 6, 4, 9 => 0x3102c040a0d09980605520283c34601988041a00099806081f8140411602808142f08899874050102834266018fc040a08b6980602050684d8f6b300c0a020d0018069102808141a63a00d1402050698060501028345762201538020506980a02a7828342c60005c0a020506941005010681c2c6
  | 6, 4, 10 => 0x31008141a1303d8825902808141a60280834001303d8060802808347c60b8200a02050698e80302808341d600014042f088014060501140141e60000834262d83d406d402808141a63a3e4040a0d0999f20304014041a60181404ef0d0999f205010283536601b501005010698063f0280814116
  | 6, 4, 11 => 0x1808141a7b89980608010684c1d67c80c041a00099afc0302808141a600014045005079400030280a001a5454b40a020506980662010684c5b63a00c10020d099ae4030280834006018200a020d4d98000802808342c5018200a020d039acc0302988140e6018200a02a786980003010684c1d5
  | 7, 0, 0 => 0xc0a0a0d04468c0304014040a0d045ea2032c814040a0d3800000304014041a501814c402050683ce003a00c0a02051198013701814040a0d3000060531008140e6019640a025202834f4701815d80205069c000302828340e1a300c100501028340e70060c06050102834c00019480a0205069800030280b040a0d3000000802808342f5
  | 7, 0, 1 => 0xa0a0d0bc68a0004014040a0d0bd8063f028080e0a0d3800060501028344960000c0b410102834c0001814040a0d23d8014001814141a1a3001bc0302828343466f00c10050102834e032c814040a0d079c007401814040a0f30000652028283434600014040a0d0d01ec74018fc0a0205069c000302cd4040a0d30000aec01028340f6
  | 7, 0, 2 => 0x140428050681cc0302bb0c40205069c000001814141a1a2800e80302808340060000c0a02a102834c000000c040a0f09940000018200a1a1a280c0a0203828342670000c7e02050684cc002080c0a02050698000302808141aa23000060501028354363a00c0a02050684cf453a00c0a0205069c065902808141a03380006050e0080e1a6
  | 7, 0, 3 => 0xc040a0d09964c00018200a0a0d0d18005904814040a0d300c0a0252028340e7019640a020506868e0002808500a0d0458065902bb0040a0d3800820302828343460000006020d0004ca0302870040705069c00030281c141a073000060501028343860000c0a020506954c000181546020507980003028080e1a00352ce80302808141a7
  | 7, 0, 4 => 0x1404a4050685ed666f00c0a0205069c000302808141e1334fa8e0302808141a73a00c0a022382834e0302808141a0f289c060501293040a0d38000002050684c0f5018fc0a02050684ce0302809480a0d045c00031f814040a0f30000a0203828340f601814040a0d0d0a2e00a380c040a0d099800032c8080e0a0d3000004102808141a5
  | 7, 0, 5 => 0xa380c7e050102834f4001814040a0d079c000002808141a46a802cc0302808141a60000c040a250684cc0001814041a00099806059a809480a0d380c0a620101c141a70000c10050129034c000000c0a020f0014e80302988040a0d3800063f02808340060000006020d098b6b370181404a405069c000020814141a1a280006050102835626
  | 7, 0, 6 => 0x6050114c34a0000014040a178454003f02808141a07b000060802808341e60000c0a028082834d4701814040a0d099c0659028080e0a0d3802a20302808141a601814040a0d09964e0302ad4040a0d045c0000028a0141a1a2800060501028344660000cc402050684cc000000c0a13050694000501028342f0f30000605012f4141a6
  | 7, 0, 7 => 0x1814c40d0102834e0001814041a1316d8000302ad4040a0d300c0a02050682234701815d86a0102834e0302bb0040a0d045c000501028342607b0028e0302808340060000d28050102834c0001814040a0d0198000302a90141a1a3000060501028341e60000c0a02b00283cc0000014040a0f03d400034a0200a020d300006053d808141a6
  | 7, 0, 8 => 0x3e40602050684cc0302988040a0d099c060501028941a13380d280802808141a70000c0a62010283cc00018140453050698000302828341e1a300c100501028341e700014040a0d0bc68c0302988040a0d1c1c063f02988040a0d3b780605010283434700015d802050685ec00b900c0a02050698000002808340007ab78060576008141a7
  | 7, 0, 9 => 0x14c402050681ec036a0fc0a0205069c06050101c141a08b80d140501028340e73a00c0a020506822e0001808141a070998000302bb0141a1a351c060531008141a700014c40b0102834c7401814040a0d4d9c00032c814040a033000060531008340063a00c0a02050681ce03221640a0205069c00032c814040a0f300cb23f02808141a7
  | 7, 0, 10 => 0x608010684ca00018140407050698069402809480a0d38000608028080e1a6001040a020506868c0302809480a0d079c000001028342f132802800301028342660000006052382834af901814040a0d099c0074018200a020d350006050101c141a76f00c0a020382834e0001808141a08899a8e032c814040a0d3800000302808341d5
  | 7, 0, 11 => 0xfc0a02050685ec000180a840a0d099a80031f814040a0d38000605010681c0060000c0a020506818c00018140e0a0d0d18000302a8c040a0d31d0060802808141a701814040a0d0384ce0001a280a02050698000302808141e513000060501028341d6000000602050684ca0001814040a0d12d8063f02808141a073800060802808341d6
  | 7, 0, 12 => 0xc0a0205068e0c00018fc0a02050698000576270040a0d3000000815014041a50000006052182834a00018200a020d06180003040fc0a020d30000a02050685e2660000c0a0d0102834d4001814040a0d099c0000018200a430d2d15bc0302808141a7003780605010283cc0302809480a0d0d1c060802808141a0eb80006080102834266
  | 7, 0, 13 => 0x52c06050102834c000000c0a0a0f0d14000815014040a0d300c100501028341870052c06080280834c03040fc0a0205069c0005010a00e0a0d300006080290c141a60000c0a02050684cc0001814040a0f23d8000501028340e07b00da80531008141a7000000a020d0bc00a0302808141a0f0d1c000304014041a13300006050102834186
  | 7, 0, 14 => 0x63f0102822a001f8140428050698000301028341e1330000a6201028342f6a000c0a620102834e000000c0a62050394e80302808141a0f3d2c060802808141a70000c04a4050684cc00000200a020d03d4063f02808141a6d380c0a6201028340e7018200a02050684ce740181404a405069c060501508141a1338028e0304014041a6
  | 7, 0, 15 => 0xc0a0205068f8d4001814040a0d039c000302808341e003001f20302808141a60000da8050102834c00018fc0a02050458060501028341e1338000a02050681c2c601814054f050681ce0304014c40205069c060501290141aa9b80c0a0252028342670000c0a620102834c0302cd4c40205069c000802808141a07b000060802988041a6
  | 7, 1, 0 => 0xa000c100501069acc0302988040a0d3800e80301028342660000c0a020506a6cc0001814040a0d039800030280a9e0a0d3000060802808340e6
  | 8, 0, 0 => 0x14040a0d03d40003028083400501814040a0d0998063f02808141a60000c040a0d099406050101c141a63a00c0a02050698060501028341e60181404a405069800030282834345018200a02050698000302808141a50000c1005010694000501028342f5a000c0a02050699bc0302808141a6
  | 8, 0, 1 => 0x1814040a0d0398060531008141a6
  | 9, 0, 0 => 0x302808141a5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 58
  | 9 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf9080001f2583c0bff21781fff63fff000001c1f27c3c781b9718118e42
  | 0, 1 => 0xffffe001f2580003e4207ff8369f0fc000019fb9c6f7f8800007fffffff
  | 0, 2 => 0xfff000001c1f27c0073e4b60007c960000f92c000000000003e420070fc8d1
  | 0, 3 => 0x1c00001fc60da4c000000067eff9fd01df909a039f25b3ffc1b4980e7c96c
  | 0, 4 => 0xfdf93fa1fa006f7f8c1b49ff183693fe306d26001f2583f881bd97817ff62
  | 0, 5 => 0x1c00001ffe0da7fc0c1b01800000000e0f93e1ffe000003f0004e07000000
  | 0, 6 => 0xfff06f7e1c3f27c7ffc0006f8f8360f000f9081e040d80bffc004e07efc9fd
  | 0, 7 => 0xf1effedc00000003ffc1b01f8180000fff06f7fe3c00000003e4b07ff837bf
  | 0, 8 => 0xe0f9080039f2100073e4b67fffffff0e0f93e003bf25b7ffc1b07f8f83602
  | 0, 9 => 0xfff00c05ffe00030003ffb70007c9f030200c041fbf27f407000967ffff9fd
  | 0, 10 => 0xfd0013a001ffffc070000007000000cfdff3fbe3fff93fc081b0107000090
  | 0, 11 => 0xfffcef7fe040d80bffc000007e800000fd0037a1c1f27c3f8bfff900000000
  | 0, 12 => 0x1fc60d80c3f3e4fe7f183693f1e06c1c1f9f27f3ffc0048fff80000
  | 0, 13 => 0x1cf92d99fbfe7f4003fcfefff836930e0f93e1801fe103ffc1b498007fff2
  | 0, 14 => 0xfe206d246040180bffc1b07fffffe42f0206c047fe01effc7c1b07f8183603
  | 0, 15 => 0xcfd00001e3e0deffc7fffb780e0000c0fdf93fa001f258007000007ff83692
  | 1, 0 => 0xe0f93e1e3e0d83c003e4fe7ff837bffe30000063c0180838000007ff8369f
  | 1, 1 => 0xf0206c059fa00000003e4b67ff8360f0fcf93f9e05ffd8bf8c1b49e7eff9fd
  | 1, 2 => 0xfff06c1fffffe7f400000007ffffffffff00c046040180bf8bff6978f03602
  | 1, 3 => 0x3e200c041c1f27f4073e4b667e80000fffff3fa00000003fffffff87e00000
  | 1, 4 => 0xfc00001ffe0c034070000067eff9fdfe3fffe61c000243ffc00007ff80000
  | 1, 5 => 0x31080039f25b0073e4b00707c840fffcef7e03a00037c0bfc2078167602
  | 1, 6 => 0xcfd06123ffe00000383e4f87f1036020fcf93f81c0006c3ffc000067ee71bd
  | 1, 7 => 0xfffcef7e1fa00247003fc200007ff6f01cf92d81f800033f8c1b0167ee77bf
  | 1, 8 => 0xf1f06c1ffc5fffc83f720deff1837bf01cf93fb9fa00003c7c1b07ffffffff
  | 1, 9 => 0xfd00001fc600243fff3bdf8007c9fd000fffffffe0d80bffc1b0100e7c96c
  | 1, 10 => 0xfffcef7fffe00243c0bff217ff7fffe000ff3fbffe0d80bffc030107efc9fd
  | 1, 11 => 0xcfd00001ffff25b0070000667e80000f02ffc841c200247fff3bdffff80602
  | 1, 12 => 0xc00ff081fc7fffcfc78000000e7c96d0fd000019fa006f43f720de8007c9f0
  | 1, 13 => 0xfdc837bffe0deffc0bff2167eff9fd000f93fa03800000383e4f818100602
  | 1, 14 => 0xfdf93fa001fe7f73f418def8f80000fff06d3e1c20000038000000707c9f0
  | 1, 15 => 0xff3fb801fe10007000000707c9f000000c0460400003ffc00defff00000
  | 2, 0 => 0xfe206c05ffe0d808000c42007000000fff06d27ffe00277fff3bdfe7eff9fd
  | 2, 1 => 0xfe306d26001f2583c0fff21ff1ffed3fffffffe001fe7f7c0be4200707c960
  | 2, 2 => 0xfff00002001f27c0003fcfefff80000cfd00001e3e0d83c38000007f103692
  | 2, 3 => 0xf0206c05fc5fffc83f400de87e7c840000f92d8001ffd8b3f720def817ff62
  | 2, 4 => 0xcfd0637bffe0d83f3f400007ff8060230200c05e3e0d83fffc03017f183692
  | 2, 5 => 0xffffde3c0d83bc0800007ff836930fdc837a1f9f27f00740006f8f03602
  | 2, 6 => 0xfffff3fa000006f73f7fcfefff801b0fff06c1c1f8006f03f4000000e00000
  | 2, 7 => 0xcfdce37bffffe7f73f7fcfe80003603ffffffffe3dff9380001b07e7083091
  | 2, 8 => 0xffff93e1ffff2103fffffb70007c84000006d279fb9c6f7c0be4207ffe71bd
  | 2, 9 => 0xcfdff3fa1c0006c3383fcf87817fe42ffffffffffff27f7fffe42000e7c84c
  | 2, 10 => 0xf0206c059fb9c6f43f400d807e7c9fc30200c04039904b3ffffff907e801bd
  | 2, 11 => 0xcfdff0819fbfe7f7fffe4f87ffffffe31ef9edc1c1f27f3c7be4b667ee71bd
  | 2, 12 => 0x30200c05ffff27f3c0be4200000000dfffff3fa039f25830741806fffe77bf
  | 2, 13 => 0xcfdce37a00000003ffc0301181006020fcf92d800000000073e4b667eff9fd
  | 2, 14 => 0xe0c8361ffffe7f7f8bfff97817fe42cfdff3fbffff25803f3e4f87817ff6e
  | 2, 15 => 0x1fff9c6f7073fcb67fffc96c00006c05ffffe7f73f7fcfee7ee71bd
  | 3, 0 => 0xfffffec40000180bffffcfeffffc9f0ffff90801c1f27c3fff3bdfe7eff9fd
  | 3, 1 => 0x240039f25b3fffffff80080001fffff0819fbfe7f7f8bffb118100602
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa80f4900ab156da3e43ff44025d0163fffa02015d1e97c2b3152f219398e77
  | 0, 1 => 0x5fdfe09140583e43ff447dbafe9fffca02019b19c623fe280807ec7ff88
  | 0, 2 => 0xfffa02ef5dfe97dd5feadbfaac55b08ac8f4bc159140401442ad04299d5a1b
  | 0, 3 => 0x57fa02ef546a924c09c003bf6c7f588a87f490eab956db3f63d2c02ac55b08
  | 0, 4 => 0xac8f4b000de005dea115272575fa593aa7549effb1fffa15e02dbc02450160
  | 0, 5 => 0x55ca0200a6e1687c12e808182450100acff4b0ffb140403ed17f4e57450100
  | 0, 6 => 0x5580b6115d7e97cfffe8083a8b85a0f537ab4feab156c23fffffce2ac55b08
  | 0, 7 => 0xfdcfffd80df405dfffe8081825d010006f002effb9404001228080577aa5f7
  | 0, 8 => 0xae8f4b00ab956c21572ad867fc7fff8ac8f4b00abf56dbfffead87a8b85a08
  | 0, 9 => 0xfffb0a27fff56c300017f760002a4f01070140eaff56dfc13000b27ec7f588
  | 0, 10 => 0x270002e000bfa215fe808056450100dd8ef711f2fffa3d4402d045747a590
  | 0, 11 => 0xdd8cf71000000003fe28080577d0100048002015d1e9643fe3fffc01180013
  | 0, 12 => 0x558a02015d74040ff73fff65402a4805140b419ff9ffff3ffe8089fffd5b08
  | 0, 13 => 0xfdcfffd9fb1ffe200017a7c7fffa593ae8f4b01d21fd223ffe80898002fef8
  | 0, 14 => 0xaa05492024e029dfffeadbfffffff88f90ab4104de215dd4402d0400180003
  | 0, 15 => 0xed8a0200a2e169fd57eadb7a8a05a0caeff4bee0000018156280807fffa590
  | 1, 0 => 0x8c8e4300a6e169fc0017f7e2bf85b7faeba0200abf42c1ebbe8080553aa497
  | 1, 1 => 0xa8054901bb9404000002d367ffd5b08ff8ffff1fb1fffa2a8152487fc7fff8
  | 1, 2 => 0xfdfab61ffb1ffe2008000387ee7ffecfffb0aee44e211dfec3ff4c7ee7a580
  | 1, 3 => 0xbefa160f5d1e97dd562adb477c50100fd8ef71009140403763bdc47ee50100
  | 1, 4 => 0x57ca0201fff56c33f7280806ee77becaebf4be7540a9243ffe8083fee50100
  | 1, 5 => 0x127214eeab956c21572adb45647a580ed8deb1000e0001fe43bd446c867a88
  | 1, 6 => 0xef8f4b21ff740403fe3fffc7fc55b08fd8fff100d0005c3ffe80b26ec67b88
  | 1, 7 => 0xfd8ef710aff4044f643bd4400005a6f55cab6ffff956c32a8d524066c67b88
  | 1, 8 => 0x5170b4115d1e97c01220080551aa4f755cab6ffbff4040157ead87fec7ffe8
  | 1, 9 => 0x57fa0201546a9243f63fac400005a7f0005fdf1fff40403ffead842be55b7c
  | 1, 10 => 0xfd8dff11fffe9643e53ff767fe7fffc0004f5d9fffe9603ffe85bbffffffff
  | 1, 11 => 0xcd8a0201fff56db1572ad866ec50100f97ffd1e0460004f36338c47ffd8f17
  | 1, 12 => 0xc90ee111546a93cff6280802ae55b6ffffa02019b10040116228840002a480
  | 1, 13 => 0x8c8c4301590a9603ec3ff7c77c7f5f8000549ee09940402ba3d2f019388e77
  | 1, 14 => 0x6fa02ee0009c3a232110c02afd0100ffffff3f5d740402ba280b85647a5e0
  | 1, 15 => 0x5e911f21ffa2157280b2575fa5f3027108ee64e401dfffe80bbffe50100
  | 2, 0 => 0xae8f4b01fffffe2089cc23bd77d0177ffff4b01fff4045f77f3dc7e6c77188
  | 2, 1 => 0x2300027591e9603e4fff45fd9ffe9bffbfff360009ea23e43ff445747a5e0
  | 2, 2 => 0xfffa0206000bfbe00017f7e7ffd0170ffca0200a2e169feba3d2c07fc7a590
  | 2, 3 => 0xf905fd11fb1ffe201a000b87fe7ff880000b410000bfba336310c07ec7ff88
  | 2, 4 => 0x4580a211fb156c23f6280807ffd0103027000eea6e1687fffec280551aa490
  | 2, 5 => 0x5fdf9fb956c33f6280807fffa5f7cd8ce3115d9e97d157e8083aae55b08
  | 2, 6 => 0xfffef7d8000001dfff3fffe7ffd0170fffab6180d8005d01be80802ac50100
  | 2, 7 => 0xcf8ce3f1ffffd7e3b63faf400000003fffffff1f29ffa300002d07d502a490
  | 2, 8 => 0xffff4be1fff56c23ffffff600050000000549279ff9c7ffe43d2407fff7188
  | 2, 9 => 0xcd8ee3d15d1405c3fe3fffc5407a480ffffff11fff56dfffffffc428a55a0c
  | 2, 10 => 0xf90f4901df1bd6601bc00b82be55b7c22310826ab916c33ffffffc02600164
  | 2, 11 => 0xddcef7119b19efb3f63d2c07ffffffc55fab6df5d1ffff3f73fff666fe718f
  | 2, 12 => 0x300007fffffff3e42ad0400000007ffffeb10ab9405814502d0677def59b
  | 2, 13 => 0xcd8ce3ff500a9203ffe858390008400ffcfffd8000001dd162a8b46ee77b88
  | 2, 14 => 0x8e8c43e1fffffff3f63fff428855a08fdcfffd9fff40583ff3fffc7c87feec
  | 2, 15 => 0x4000c9fffdc7ffb63faf47ffd5b080000b411fffdee237ffbdffeee67b8c
  | 3, 0 => 0xffffffd00000281ffffb8f47ffffff8ffff4b01191c878336f38c5f7fff5ff
  | 3, 1 => 0x48002c009940593ff3fffe00180003ffffeb11df1dc7a3fe3fff419388e17
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 31 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 31 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 400 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 400 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 400 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 400 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 9 0) :: stateWiresD n (ids >>> 9)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 9 0) :: stateWiresS n (ids >>> 9)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 14
  | 5 => 976
  | 6 => 1469
  | 7 => 259
  | 8 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xecf3ff45e010ccf883c5f7fd40fe98b038875b44369ebd702dd8b08a247c9ec7238f116017d34b5614043b700ff7be8109ffd74000596e88
  | 5, 0 => 0x93a8f8e091ce841091b452108ee1893081a2c6707d8e5c607c9a46b079f93840790ab05078d3921078a789c07718b76076cfeda071e576e06db202206b14d32067901b3066f21f4065fa373064f2f38064f0f6e0645cc05060ec9ad05b5fb5a05a47612059b4c01058e26080586997c0578c0b0056e69780564767d04d4737d04955267046282c10400cde903f662af03e6314403db6a9f03a2122c038ba2ac03891ea2037a71c3036ec4170368295d033d054702e4134d02db0d8802be43ea028c5669026e2b9b0253f204021c62c8017ac107017038820150c810012ae32a0104d66800da1797008275b10066417e004fb8f5004ab1430026a35600124ee7
  | 5, 1 => 0x14d1ea0814b6bbe2147ab2ac1413a87b13e4b8ba137f825412fb235712f0515d12c7960612b665bf12609571120d9953120c5c8611f5bdd01130293310fe885c10e18bce1089f682106448bb1043df120ff510fe0fb3fa910fb3b2c20f865d130f7798c50f70de340ef75dc40ee6c3550ed1d4fe0ea83e060ea618bf0e962d3d0e5a442b0e54ed750e3138d90df3cbde0dc36e210db6d56e0d903ce20d5e39cb0d4243070d39925b0d2e4dcf0cef27a00ce08a740c9b5c330c99170a0c7e64e60c521a350c1a55ad0bb5f1e70b9aff550b8291820b4e61830b128f1d0b08e8760adab5290aca49e40a5f1f6e0a20c96109f52b92099f11940970a5d3096e60aa
  | 5, 2 => 0x1f242a5c1f11741a1eb82cc01eb1ebbc1ea437b81e1560d51e0aab151e05442e1dfb63ee1db90ffc1dac343f1d9c7a4d1d0a45f01d0a081f1c8a99b21c6a7aa31c55c1d41c441c591c3f9f7b1c22bb091c1bbb571c1b31451bfdeae51be147331bd4748a1bbec1b01bbb2b881b67a80f1b48d2771b21fef61b0811681af924161ada6a601a8032641a72152e1a71c3ed1a3d9d911a24b10a19e8086919bd557a18de7a3b18d3348518caa4de18abae79186c511717f23f0017c4e41717b655ee17b40f3d17a786e0177e25401712e7311703117816ff3b1c16c7736e1680dd66164afb4e163e289d15f443811580f819156162e2155acdab1531bfa8150fae74
  | 5, 3 => 0x2904802928f2cd5828f27f4e28e8167f28e7bf2c28e1c41028556a7e2847cde7282df778282ad86e28124d6727f37da327c7779527b0c80e26fc22bb26f1387f26a483da269d2b1a267db344265d1d34261cb16d25c589fb25980721256ff56324f8e71624e6281524c2dbc02456b928244eb939243d2aa7242a911b241ff8cb240e5e3223e61e6f23c02cce238189f0233a6567233750bc22e630ff228d8b08227f9cbf2271b741226651e722607ced223c2a7a2237925722149b1d21760a8c216fccb4216b000f215a1f3321593369212f39c520bce6b120919b5e203b66572034be7f202d3e5520148438200f583c1fc2caf01fbbce941fbb7a9f1f74b357
  | 5, 4 => 0x34b648d4347fa9933455a7c53450b26c341f3df03408d25033e1f1d133b81584331fc4e632d0849a3285f47b327f558b3251184c320fc10131c95a6231b94fe531b1c58231926dcb314763b630f6cc4e30ed7b413027d66c3020a746300ad86e2f4ff63f2ecc07262ec36d952e99160d2e952c8b2e7abc652e42fd0d2dddc9b72dd945062d96d8c92d7d99e72d7af1e82d540cd22cd74de32cba81e82c8c3e182c4ae7012c40fb5b2c2707b22c12758c2b85ce532b4100d42b2397d02b1e34032b058a902ae4ba782a9048932a6bca8d2a40b6b52a1beedf29f9d4bd29edad21299ee8e32997bf392995b405297e80bd297c90512960d364294db75b29072f88
  | 5, 5 => 0x3f762f7b3f7531833f6de0e93f5f81303f5707d93f078b2d3eda83553e9393e73df0e5ac3ddd90093d8dad733d5fc6fe3d5870f03d41182a3cfdf90b3cea08d93c90d3743c34cad03bf7a6e23bcc9f283b7ab73f3b5e59003b5452e23b4f490c3b35e04a3b2d12023b0dd7453a978a453a8ee4a53a4fea913a3c5cf23a2831953a0058e139a715ef396bd7043956d9d9391cde2138c7e6ec38bf9192388940ff38643a23384117b6381f7f58380c1a8737e0ff3437c0756637b0f76a3784cda2377e1aa3372c873d36fe783636f9366136e3839036de907536c0d28f36bef9e836bd161d36864a9736785b723660955a359d0d1e359494453509df2b34e40645
  | 5, 6 => 0x47a48b4d4761cff5474629604745621f473ad3084739a1cc46d159c846a45f5c464c30454649ced1463a0c2646328b7746264cfd461ff31645c9e27245c405df458585bb4524e4ac44f74d4644d3e70844b9faea44a1a59f449dbce8447a567d44655be54446ae0544101ca843ccda1a43ae2600434193a5430f55c642a6c1e642888ccc426ea54e424574a04227b9464224301a42123842420539b541e08d1341c3bbe141902025418f448a4180d27241682c4a4152090c41352c7e4128bc80412811154120dc7340beb80140b337d44096abfa408327504021bbc740168ef34014bf393fe679fc3fd4fd803fcbebed3fa0fe363f9720d23f8793a83f7df212
  | 5, 7 => 0x55dc0bb655ce663e55aae9f95520dbb954df598f54bf6ac254a6192a53eb8b085375b3885327cda353175ba152a5124a5295a8db52876d6e52056cca51f0195a51e9fd1251ccdf16519265cb51354b0e50e4d4c750c704b650bde1b8505f859650201de24ffd17434ff8886c4fd926a74fc75c854f566e1d4f3c86504ef0fa094eedc47b4ebf46b24eaf55914e5099d44e15c9e04d29d3fe4cc9ac494c90311c4c8356234c56974c4bf063db4bcab7114b2d79d94b26dae94aea32394acf95c84a70dfc0499134de496e89504931213049310f4348bf07be48bc5e9b48b25dcc48b24de6488d3009488971884841d48c4837852f482ccf6f480b76f848066372
  | 5, 8 => 0x62ff502f62aa683b628d2eaf62611678625915ea61f4dba56169501161627b356125490b60b0d52e609f7329609337ac606c0f5c60547f3c6028e8835fd499cf5fd2d7a25fa07d065f8e83995f5b90e75f2205875ec778745ec22fe95e9e9fcf5e62683f5e3cc83c5e3c4bba5dfa0a4c5df6d6dd5ddd40885d9882e75d9629045d4158fc5d0cdc935cfab80c5cbae42e5ca015535c3abdba5bec82db5b8adb115b4975cc5af6c95b5ad59bfa5ac63c485ac61ba65ac296ca5a722c2a5a1f34d25a039b965a00c68859faea6659f98e6a59e216f1596cacad586f74ef58156647580b675457f2987f57d447a1578bd61c5693a34a568f480c5630d91f5608804a
  | 5, 9 => 0x71fa24817131100770f8ab6770ce305870b7558f70a201f570885186702ae5046fc95b1b6fae18a36f72a1496ed918c36ec3c2666e8eb30b6e83df5d6e42db476e0659a76df905c36dea48406dbdf9656db0cb8b6d62f6c96d4f49c86d4d9e886cca85746bcdbc4b6b5928fd6b3239706adeb3576ada092a6ac122d86a9f2f8b6a870e456a3ba28a698805b8698247d06977746d696dc32469656716692fc86e6916caee68e11ee468cfb52868be804268af435c68920ce2688266f467ca32e9668fa934666d49586616f5f1660b50cd65dcaee665407e4d652e937c649212ea648058c46479e29e6462c8a66444c5e86430380463b7481963a51f39638d01e3
  | 5, 10 => 0x825afa04822d5a1b81d3bead80e47988809b445b8071b847800b6e117f7d61f57f7447bb7f28cd6e7f084f387e7954c17e2557db7da989617d908d537d8edf177cf3bb027cc67f6f7c8800387c77e20a7c3c15f07c0d29bc7c09e8487bfe170e7b5fe0e67a4b405b7a4254997a2702ab7a0fd6fb79ce778579b89d34797e80437943b4337941ad9e78ddab41786d6b3e785863d278352a86781a43e9780293f27709ed9d76f1429b768de6d47610c1e175fc93a175ccbbab75a7d3c27567e3a1750a50b874d9201a74a74eac7425b4c473e3465273b337bd7381356d732e89107312c36172d22cde72a2054b729d57a9727d1d62723d2d4172143dc87203cf23
  | 5, 11 => 0x9a44a59199e79664996f9b42996d5e9f98e2b8bb98cc2c859884efe897e0457897a88dec97a4915b9790f73f975573bd973cce359719ef3196d23b8d95e5157495d5629195b4d80295323ee493b42784923a427c9141c997912d033a9114f09c90fa59469092b512906392cc901b6df58f7cd8dc8f28f35e8f28de258ee885828e28e6038dde92158dd96c738dcfa2e68d9323e18d324ab68c0431338bf142828afe2fa38aaeb613894ea55e8935b8de8809351087c43c7e87b5db268737fc3186ca38b08687d71a861037f4849e5bab8430f56583f8e47583d2cb4183d19a0583c3a54983ab1b5583786b8a83446b5a82f08cfd82a93d6d829fc5f6829b4afb
  | 5, 12 => 0xaca93f64ac1fffb2abc6cf86abab4b52ab7fd090aa536485aa0a188fa9e6a521a987dbdba9737e5da92b7524a88094f2a760e98ca74c0217a6faf708a6f06992a6e94562a6e59f48a65ed76da5ce9549a5ada33ba574c3f0a4f0a306a4e15743a4bb1c0ca47e3339a4542372a43d6dfda3e8702aa3c5b332a369bf33a311e7caa304c2b8a2c3edefa29f71fea20deb96a1d9feb0a1cf3f7da18faa57a18a40dda1537cd9a090243ea08a3f78a03a78e99fda0c589fcf63619fb00baa9fa765719f1e56b69ed08daf9dd492579dcfa62c9d5f89189d55d0fa9d07415b9c7a175b9c2853099bf6e2e59bb4e32a9b48e4a89b1af6f69ae6d5a09acf47bb9aa9dbf7
  | 5, 13 => 0xc4d4fe70c492eaf1c42a0750c40dcb09c3f5e46bc3e7a595c3cf4b35c36a9dddc20c41b5c15ce069c1456b82c101af11bffb7578bfd198b2bf87a7c2bf6a5b9cbef089ecbee4a295bee18b55bece8894be1ab522bdc258a8bcda4e93bcc71c99bbf09ee2bb6cd156bb5ef272bb29286ebb188780bac054e7b94b17b8b8cb3cffb8c02a3ab6cd2d4eb658ae7bb6019ce4b5891c4fb58890d2b563c73fb52842e0b5051549b4df0287b43381eeb42842a6b3a1cd34b3662a52b30038f1b2d798c9b2d7097fb26930b2b244cd1cb1cbc3dfb0d84155b0be9c9bb078b172b0455725aface269af810941af7edc6eaf66d94aaed0d5b3ae53336fae03c114aded81f3
  | 5, 14 => 0xe77ae7b7e6ff14b0e62c9478e4b461c0e414e5ede25bb8e7e19273b3e0751028e04f156ee03dcd1cdfa43080ded16317dd0527ffdc67fe19dc099140dbc9b1b6da924400da2ab39cd9b854e1d91ae0edd8926287d7dd4b3cd7d5d6ffd7baaacbd78304f5d647b956d5e313b6d4ae16b7d4735d4ed2a85fa5d2a2ca9ed2665fbed1ae4145d14a9589d11133dad05e3cffce26f332ce1fdf29ce03816fcdf4d0b0cdc4abeccd33e71dcad69dc8cac5ab88caa9a933ca011d10c9ba5ff3c95afaa5c8e3b985c8d02807c8b6a693c89f783ec7ffb4d0c7f0abfec7d06a8cc7896eaac76f3813c6d8886bc6c66866c6ae4cf9c5bb24e0c52becacc525899ec4ec75e9
  | 5, 15 => 0xfcb3484dfbd32d4efb0e9b70f7c01da6f71d9b9cf5e4981bf4af6b7df424b7d0f184b51def71ef7aee7c5b2cee452d7beaa59e17ea2c8abfe95a4aa8e7bebc20
  | 6, 0 => 0x53e10aa050e090e050300860502d10604e11b6404a648100499f8ad0480980c046d7d0d046142ed043edab104166f31040af7e7040787cf03f3007003ed16f8039b6bf4038ba2ac0366c127034d6e2a033d0547033a0bce032ffec90312fa7d0307898b02fccd9e02b0f06402a872360293309e028790ec0286c3fb028054ef027bf796026f726b026b085b0258152c024f2c87024652ac0229a14402274ca80226b13e02044c4201faf53b01dd375501d84a2601cacaa301c474d001b665040192db4401836db80134fb1400c1e6a60095fe58007d0b150071b2040061fba4005dde9e005183e90043396a003c0ac7002bcd74001d9a0300124ee7000bfeef
  | 6, 1 => 0xd1ade0d0ce9d6f70c99170a0c7c150d0c3ba1bb0c380f8a0c18cef30c1494a60bdd045a0bafa0820b5e997d0b33ccac0af3f5660a97b53a0a783cb20a527e2b0a49ecec0a12198d09f9c70e09f3cc5a09e2d53209e26a2409b3bbe509b254dc09a3d86f098a73450974acb7096e60aa09699bff094534ad09397af1091473dc08ea0ced08ce59ae086dba79084f87fb0807e47a07f78ab807ee870e07a6aaf6079b6018078d392107715fa3076a8103073af075070a511c06c6225406bfb5d306b863c306afbd0206748bf1066fc16c064671b6064369ff06265a6205cf3eac05b38cf005ae739b05aac3c105a9581d05a3a34e058cb9a105619231055c6c69
  | 6, 2 => 0x138918ad137d0753137b80d313677a97135813771355d8d11326348a12e7204b12ddc6bb12ad2285129530761293b1b71261d1ac1249a94712461eb01215da9d120d995311f9f66111ac0e56117fa3d5117e42e9113d7a22112e2006111d5ed81102bcb910e18bce10c692c610815dd41070ecc3106662df10595416102fa63b0ffd05e50ff3a69b0fd3fb870fcbd32f0fa5d8650f9f7bc20f968ca50f826c250f5363bb0f50ed950f1b68500f0569e00f0543b00e9b23420e9a226d0e6bed2a0e6369570e61cf220e5e830c0e2e76500e28f44b0e07c5ae0dfb81030df60a700de9d3920de7bff10ddffac20da2f3120d874c9b0d603d620d57095a0d4a2570
  | 6, 3 => 0x1b9e420d1b1abfa21af5f60f1af5ce241aeeabf71ab5cd291a6e98f81a46889e1a3d9d911a39c57d1a38d8141a26dc4a1a16bc871a0609441a02149219a226b61996f2b619715fcf18ee2d6218e3902518c456a2187003ee18172fd718165a3018044fc917f4878517e81b2917d772eb17b76e34173d414d16f5974916e80b8316d4ca3316c23c9a16a63733167340ec1672e035165a6ab1161ffd681619031d15dd45f515caccce15c8293415706ef3156a48d31539161d15384fb3151d3c1f14dabd0514bd77da14bc53df14acbc8b14561a16141c52e414124f8f13da2e3313d3e4ad13b4ace213b16dbf13ae7dfe13ac9988139ba3231397d12f138a1125
  | 6, 4 => 0x212ffa8e212ec7c821218dda2120075a20fa5f5820cabb1120b8053b20a1408f20995310206be9712051a90c20481a292034be7f2024f9841feaa5371f9fbe151f9f9ad51f893f6b1f7c0f2b1f6dba861f5b853f1ed702951ecc4edd1ec46d371ea743401e7626251e5d76eb1e5070961e39f52a1e25e45b1e2580a61e20ac6f1e0ae9661e09178f1e03f1c71dec13431ddee2301dca61691dc1de941d9c7a4d1d8d4edb1d8222621d76d0b81d6540881d48dc501d3e9a801d2a58f21d26f2ac1d1fe33b1d15026b1cd12fa41ca110e71c9f0d331c9d62101c9a30ef1c9359631c7409f21c46fa631c353c071c0e46851c004cf21bfb1a1f1bcd7ad21bc1fa9d
  | 6, 5 => 0x28ea31e228cec73328bcb66a28945074285d9a7c2819200d280ad58e27dd5e9b27b6cc9c27917c2527905800275790002755477b2742a8a0272c33b8272b38932729ced12714cb47270fe1ba26f6660326e8400426d6c1b426d66f4a26d2e27b26c4326c26b7507c269f15002697daff2679b96f265d9e802657aaee262c87842602d82325edb7f42535193624d82c5224bb8c3024636c94244abdba2438514123f5d9a623d7b03223cc459b23a82c1b238cb19c2386b28e236dc4ae234107b7233f3a98232b0cdb2314682a230ecf5a22dd9ca422d810bd228500312267263c226651e722599ba022158f9a22129e4b21f898c321cc15b12170fdeb214c2bb0
  | 6, 6 => 0x2f7b71f22f6e934a2f66a7d32f5d5ce72f1584722ef5cf8b2eda6ccc2ed67b4c2ed17c532ec099cf2eaacdd32e91917f2e5c8bc22e4c606d2e38f53c2e31ce162e2a957f2e0e0dda2e0bb5d72df0b10d2def36912de4e8cc2dd69e4d2dadb4f62daac2852da06c8b2d91e3a02d7a7f0b2d760fbf2d4f1bbe2d3fafc32cf1a29d2cf1538c2ca8b7882c5aeec62c36a3842c2c4f8d2be9d1d12bd5441f2bcf23f32bcc83902bc532f62baf62f62ba8cae02ba42b672b95e36f2b8ea5a92b31d5622ae4ba782ad434692ad1da792ab3fe9b2a9f3de52a3eb7762a1beedf29fd525229e4ff8029d4b78e29a4d37929a42bec29a133382982614e2937ea382907c60e
  | 6, 7 => 0x35d29d3235c9918835c0774835b99406359d0d1e3584a3573583ffcd35690c9835367c463516ae573510db9335080b92350734af34b05e4f34ab323b3494fb79348ed73c348acc1b347fa993347955b3347536ab345f73d6345db57f34435c43343c8eaa33d1c7ee339d7b6d3394896a33922515333381d43330c95133126f6132eee43932b221f2329cd57b329c4a0132915e33325bc0e7324f3ba73235777932117f9c3210798431c95a6231bb687e319aecb2316304a631596b1c3132ff1f30d5410e30d0a90730a9638830a2e4e0309c0ce3309aee27309ac361307aea583071bfac30676eb53049978b300612f12fcc69332fbea1472fa867442fa5fd36
  | 6, 8 => 0x3d6f07083d67dfbf3d2b0f413d15d1083d00b2413cc908a63c839e733c39e95b3c2f2c4e3c23b2963c07026e3bf0e6f43bd373e63bad827c3bad2b7d3b879c113b5f30243b52e0d93b4d48c63b4a838f3b2fb92e3b0dd7453b0bd35b3af3a2453ab8248b3a8b0dc53a8a78203a7cbc833a68e29439fe304639e5df86398f139f3981784c394bf5503920fe5638daa245389af75a388e2eea3889af2e386b771b3832c1f2382dff03381f7f58380f3910380e07d437e0ff3437dd65dd37a414b137936f5337868d6337805e25376717e63758cddd372806df36fc7e4e36e475a536d703ab36cd060436c831cd36bcf4db369d83cb364db46035e61fde35d2c0ef
  | 6, 9 => 0x45a0a4cd45893cfe45631431454a20fd451431a64502742444f82f27447bce9e4476c4b5446cb854444b92d3444abef044399c1643f8c1e643f23ae7438996c143833bce437db2a9433cce2842cbb496427c3cec42215b1f421f6a9d420539b542023c0641fdf0dc41d8b2e841c788de4178692041782dc64151183e4136ab9c412a6f454121374d40d54fd840d4c2e940b1127c404087683fff155e3fdb46ce3fd983933fd2bdf13fbdf6b83fab01183f9fd4443f97183b3f8de4ff3f854d773f82d7623f7531833f2ed2b23f2189cb3ee011903ed33a7c3ec1bb2f3ea55e613e92ed743e7539ef3e6e04163e414f1f3e1a88363dc649703d9499103d8eada0
  | 6, 10 => 0x4c1259de4bd84eaf4bcab7114bb9f4bf4b4bde274b3c7c314b22da514b2039ac4b0c66464abed99b4aa538c84a8681084a82b9ea4a7d49104a759e844a70dfc04a2fc11a4a2c3b3c49cc1cbc49aa798f499ef41e49844f91497c7529497959324969253b48e9f6c248e480c748ad984f488c52984860ef344843d4e8483da96c4822e587482203a64821430a48194530480cf5aa4806b17b4806637247fdffd547e319ef47a17b1547817036477f4a39477c37c54777ea7f474e5899474ae8244743ab4f473ad30847395e6046ca68f946c3f1824699a1b74680a2c146795f4346678488465afb59461c8b614600f3b045fba76845e52b7945e125c145bf4062
  | 6, 11 => 0x54da941254bc2c0b54ad4c6d5472438a545e8bd2543eb99654200bae539ebd5653799380535ac4855325b9b1530cb3b45309d84a52dbdf9b52adc3c7528e1145523400f3521b33c551e9fd1251dc199851c4ee76519b6eaa516bc81051478d2a50fcc6e850fbaae350e5888a50beb60d50bde1b85084eb3b504fc4e14ff924524fedd10a4fdb3a8f4fd4a9d74f674cbc4f635ae54f56a23c4f451abe4f384f124f2cc5764f1cb44d4efb8ecc4ec325394ea037d74e9a7e9f4e311b384e2f5b7d4e1a6eed4e0866dc4dfd40134dde4eb74dacbfe74dab20c84d5eab4d4d53f2ec4ce1e6e64cdf4d914cabd1494c89cfa04c8498174c43a3144c31f5604c28eccc
  | 6, 12 => 0x5d8862145d4ffd745ce8f0535cdfa3935c952e7b5c8237115c3412405c069f785bf7e2505be37f315bc5f10d5b91576f5b8951055b855a2c5b5ef81c5b3c985d5b28f0d95ae482115aa351e45a72549f5a5dabb45a5720385a419a4d5a339ca55a285c9359fb86ad59a61fcc598d25c4597cd53659709f465949aaea592f253758d6503958c255ed5879016a583577ed5831a9c6581a250b580ec50a5805910257e83cae57e6679d57cf822457cd143157acab9757898b7d5762f41c5755f6425723ad58572036c45702c9d456f97eb956eaa2c7568e7d4956046ed755e65bb45592dd68558ff0f1558e072355871a7b552d450955270735550105d354ef6eab
  | 6, 13 => 0x67ee39f267e865a967d1f00767852a30672fc07d66f2872b66eb3da666be4b8a66a7ed3c6666dc74664ea613662b986d662b8017660fef4165eff00065eb532365a47db7656d8bc365395c32651f9d946505540264d0722a64ccf53364cb5f1264c5442f64c3839264904d8463ba4d0f6352f64363328daa630e011a62ff7aaa62ff502f62c09cc362a5bcad62a401bd6291720162402ee36220d1f6620f562461d5c6ca6192d57b61917c20618bf7ac6176687c615836f8611919046103ad18608a9f4d605812176042d961603297cc601d232e5fea2e8a5f96ccc05f7b064d5ec41a725e8e4a4c5e5d17965e5b21305e270d075e1445fb5e0f38715dfe6c9b
  | 6, 14 => 0x725c7890721cb9b1720617a87203cf2371efc07571ae4ccc711ae65d7113c61470f5adb870ee168470d4acbd70b1250f709c3f9c7075b30b704a43346fc7bc226f5cc8346f31c2306eefa2986e9323da6e8b8da66e8280b76e430f906e3167626e2a7b956e10a2af6e0312986dcfc16e6d8421196d754f286d511bed6d4e52e86d2ab0556cfcee326cd73de56cadf69b6cac0f1d6c583ce26c25d2a16c1638bb6c070fc76bf9cc2c6bf368436bb439126bb3bef86b72dbd46b3a9b466ada092a6ac8e4b76aa1c4a86a6679de6a3724176a0a0f7669e7df6069abc669698f25026970099c6965671668f17cbe68cf34176877230168613a55685d33ca680ed21a
  | 6, 15 => 0x7d629b817d2307bf7c77e20a7c19d7447bf090987bc5dc797bac637a7ba480947b990e0d7b935c217b83c8b67b62296b7b5fe0e67b4d420b7b3886cc7b1e5c337a66b4067a30be807a2833e279f8515f79c09e6279b89d347981cd8e78f9a45778ea5ebf78bbc6ef78b7c14b788f0e50788c05df785e3892785b834078228bab77801e02777ba4d7772c524b77166e7176a20982769ed081768a4ba276523c3575fc06d275f8b6d875f683a575f1f622759a9bf9759a07327592c079752c2745751c6fcd750b4f6274a6e9b574685c7d7454483f7444c898743d09e173ebb81173c6f5fc739fead3738fd9aa73557bac730b78d672e91fab72bece13729ca223
  | 6, 16 => 0x87fa33f08767d63f873260ba871e7941870d96bd870bcb418707f13187012e0486cd2a5486c0fb0f86a051358690e70986690cca860db7cc85f3cd7085dafbee85d3f3cd85b8ebb485a4f99885a229ed85742c1b8573b221854eb8a485283d06843d9b4783fc688183a273f483786b8a83706a1582c550088298508b828bed8582313e7f820fb05281e43f5581d68e87818a64be8173ec618159b52980fd8a2a808e096c802489ac800e7cbe7ff1eee27fa48ab47f91735f7f44b3c47f2997437f26c2667f0f3a637f0e61d27ef7826c7ef2232f7edad6217e41769e7e2a07f37e1bf8277e18c1f77df199667deca0477dbb74cf7db383d37d991ba47d84af38
  | 6, 17 => 0x942b51379428b4cd93dd575c93d9543d93d3a2d6938e492c9374a2409373b4d7935ce3d3934ae5169344708292ac877d9293e20d927e9640923befb89235901f91ff336591a8abbc9147f5139141c9979117a16890cb0ee890acf294903f05e890381195901636a2901003d48fe113f68fd2db2f8fcc67ef8f69c98f8f5c14c58f299efd8f1b3ffc8efe3bb08eb5e6a08e867de08e7509638df030768dec04888dd96c738dbd38b48db093b28da777998d99ad0a8d259f0d8d208b7c8c7b4dc38c606f3e8be7ff488b80fb738a8086eb8a7459a989df987c89be5dcb89b8174d8950976389378a1888f7cbfb88f6d94688f1c89288bd48e888931a6c882dc063
  | 6, 18 => 0xa1bb194ca1659b5ea164b3d1a14dadaca13980f0a115f56ca0fa3f01a0cb2c81a0bde772a0b2f67fa04a16a0a0474fa5a02e1763a00dbf3e9fd58edd9fc80f359fc609969fae02de9fa65ac29f7b0c909f3174549f2d7bef9ecdbe399e2957839d54de909d0e241b9cfe8f329cef1a329cd597849c0c92cb9c0899409bf9fcf49bf6e2e59ba202ff9b95cc5f9b81bb9e9b71f3a49b505ba49ab0bbcf9aa9dbf79aa5df949a664d869a44a5919a1b218f9a08ca7699ac1773994b0690993ba1b59936c2c798b6ee8498aab5b598a88475981ec1a398029d5f97f199e797df3830969942aa9643a50e9639ec0d963623e595ddb8d794d7e6ff94cd5903946a7b5f
  | 6, 19 => 0xb1a0b6d4b1889bc9b175fb44b13b4227b11b6fb4b099dacbb0455725affbebbeafb6c60daface269af6fb0fcaf3e7a52aed0d5b3ae6393c2adf8e4adade2af13ad9cbd8fad989242ad97bf2fad6f246bad67e6d2ad39bea2ad35eb07aced084cacd1fa43accd01d8ac40fc44ac389fffac3284b5abab4b52ab53c1f0ab46e8b6ab38dd62aaf1fcddaac855a2aab94e2baa9a8fedaa72072faa0f0842a962d356a92b7524a921514da89bfaaca7f0f797a7e4669ba7976885a78e2b3ba7836997a750ca0fa6c60f6aa66a4e0ca5997ea0a503cea2a440abcca3ddacdfa31ce39fa314de2fa304c2b8a2cc9504a2b6cfaca2a8f4e7a2921aa7a2534b17a2130047
  | 6, 20 => 0xc1993723c17444d6c1456b82c10fce8fc0c4988ac0a50b4dc08d2ff4c085c4e7c07759d3c008f1bcbf9b4d1dbf4b3f66bf229eb9bf16e425bf09dc3abee4a295be433de0be3b8545bd934d47bcfd2e72bcf8234ebcb43c9abc391e2dbb94e257bb77d2babab30a89ba89d851ba88e31cb9eb7105b97b642bb94b17b8b94b0c5cb93c6860b90b1695b8905427b88e7d9fb8817721b8523074b81aee53b80fa56eb7c4c3bdb75e2cbcb703864eb6de08eab6acdc3eb62d1fdbb5d61797b58890d2b563c73fb556b4bcb51881fab50aea53b4c278d4b472d833b45706ddb4164ce2b3d8cfeeb39a782bb2fa3c6eb2e6d832b29a675cb2340b2db2260a6bb1a84444
  | 6, 21 => 0xdd933323dd5817d4dc4f0541dbc1fc55db4a608ddae18d41daafa91cd9ae30efd9571308d92da1b8d8866371d78304f5d6fcf024d6c0afedd6a72091d633aa74d62eefead5d00b3ed55f5b53d4f47ebad4543e80d2ea9312d2e0fc8fd0f01399d06c37fad031a0a9d024832fcfaf19ffcee52c8cce26f332cdc17c46cdad204dcd5ae871cce51653cc84639fcbfade67cbc8ee08cb7d86cccb4facb8cb2c56d9cb0fe22dcaa6f66cca26d59ec8e3b985c872f5e8c86441e3c7ffb4d0c7cad8f8c67464f6c653083cc5eab210c5aacc6ec57232fac552c1a7c4b6b656c486baeac42a0750c40f57a6c3d03564c3b07b47c397105ac2ee5a0ec29b9dc8c2875639
  | 6, 22 => 0xff0fa4e5fe1ab73cfca159e2fb6c2d44fb4151e9fab6d60dfa720a2dfa5c7323fa24b87ff971d187f80de238f7277d0af65de482f5584717f4df5d57f4af6b7df4494456f438b0cef29d1e12f22d90b7f1e2ab49f1991555ef206f5fed559ffbed2bffb1eb243947eaa59e17ea3da11bea014951e9fc872ce96adfeae90afd71e84d7c5fe72c3f5ae718df22e70fa72ae7068e69e6c53b85e69a32fee5536d89e522c5ffe5223ad3e3d0f680e3cd3122e3535220e32531c1e2f4dde4e2ed20d4e2431af5e151cbaee130f235e12916b5e106bd8ae0080556dfdb1ed4df262fe6de4106fade3b59edddfe6055ddf245d8dddc072a
  | 7, 0 => 0x29e206dc29c2915f29573de429186e54275849e826d2e27b258313ae244abdba21db51da214c664420b8053b2051a90c204ce38f1ffbe6041eb9d5f81e20ac6f1e19899d1d8d4edb1bb1da701a38d8141a2c5dcf19a66dcb1943b97d17a7488316a6373316463ad91619e36c156fc06115384fb3136733c712ad228512461eb0118c6b43116db91811327c0e10f7918b0fc70db20f826c250eff21c10ec7ac510d4f12330c99170a0c8f8ce2095110c208ce59ae08579eff083b58230838bf6e080f00b6080324a10718dce90717cd5806c6225406c15cd7064f7d620594355204ef2b3004e11b64042a3ed90381888d033d054702587f5e02274ca801faf53b
  | 7, 1 => 0x601e48095e2b7e095e1f4b135e0f38715d844b105cb7dc245b9ef24d59f4d09f581a250b58155f8e552343ac5472438a53dc7c3d528e1145509a8c834f6fd5cb4ea2bb554c93db9b4c7fd29a4bd84eaf4ad47ae34a759e8449656ec4490f2e3148e9f6c2482ccf6f474ae824473ad30844f41d0b44661717422df7a841782dc6404087684003d4223fd77cb53ee011903d2da0e73c89f64e3b5ae7103b4a048c3a6b1b713a5fb8e938eb2da8370f05cb36fc7e4e36c831cd3484217c346e472e345db57f345938ed345551e23430462c339225153330c95132261acc321538482eb68aad2e5c8bc22e57c6452d8b32a72d81c1522b6896532a7fdd4329eee8cc
  | 7, 2 => 0xa21ca4bba1bb194ca19586529ec082bf9eb9aac29dd492579d4afa529b95b1459a74054a98620f5398029d5f97cba56e9578a35a9560467f9179b1e48e9b850a8d943e6f8c8569708c26b56e8c218fa68be7ff488b32a04a8a2be46488911e038863088287271ee1871dc1d087012e04850e409184dfda7984a4a2648337133a8239f0c37f03d98a7ee4c9277d2307bf7cbc990a7cb5547f7b4d420b78da62207709635375cfcb6c73c6f5fc72b13d5d725c78906de239ec6dd95f946b77f6f66a0ad5e069ab8c8268f94eed68cf3417684a53f467f6157267ee39f2674561c566a0421165eb53236529033c65007d2a647ebd886314e4ea62a5bcad60bfae8a
  | 7, 3 => 0xf9e5b874f9219bcdf70aa0f4f5f6e56df5584717f4af6b7df18e07f4eeafd16bed2bffb1e96adfeae7de3c41e707fc9ee640298ae2d339aae12916b5e106bd8ae0c13591dfef87c1def91588dde55a01db726faadacb947ad9d1d6f1d88a11b3d78304f5d72cca32d10a79aecfaf19ffcf600c8fcea83d2cce870163cb871708ca011d10c8a6574ec795ad98c4e163c0c3b07b47bee4a295bea2891abaff8f39b9f5ec8eb9d7929eb8c779fdb88e7d9fb6cb362eb4fb7aabb48fc164b29a675cb28590b6b26930b2b13225f5b099dacbb0278771af84222cae1cb33dabab4b52ab6e3632a92b7524a8270bc2a650ab2da62453c0a544bec8a4e5cfaca2c7f440
  | 7, 4 => 0xfd68232ffd4f6edffaf57295
  | 8, 0 => 0xf9219bcde96adfeab9f5ec8ea4e5cfac4a759e8420b8053b12ad2285
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x200629018001221080000400144000031480203002006490180000200400006001c40600300812000012001101800803008000060980406003140e2030019201101800c800880c004201c40000000021000012003100000c530080c0080014406001400e2000000000001800d10188000068814400004148c20300182011018001231480d8a64180607513100a3002890005180000000000080000000002513440a300
  | 1 => 0x192641018000a03880c004018840000144c0203001800510000084310800006400c4060031402203001a042100000c502880c008219240000420c52030012062901800c4018800006010040600000000040020840900000d002880c004290840000420c1203000a2641018009103880c000801c400000440a2000002464101800c532080c006001440600240022000018a06101800020388000000000000000080e203
  | 2 => 0xa007101800c001880c0009100400003248420000108429000010803480ea262004600000280e200000a2051000000000840c000500440600000c5103001a201100000c82008000009180406002040e2030019004101800c810480c0040900406000000a1000010a60101800802108000080990406000180a2000001805101800020288000020880400000008010400200649000001103880c00420144000001802200
  | 3 => 0x200429000008503880c000100c40000320062000018060901800c803880c0062982406001240a2030020a64101800c8028800004001c406003100a2000001240101800800388000003014406000000210400000050818008100880c008201c40600314492030020a601018000202880c004218040000320c020300108011000000502880c000301c406000180220300102401000000003840c00001082000030006200
  | 4 => 0x18a04101800c103880c004898040600124022030001c0510180090038800000100c40600304c82030000005082000c520480c004000c40000200062030011803101800c4008800008098a406004300220300100011000000802880c0060190406002300e203001a0011018004103880c006410a400002100620000188421000009100880c006299240600200022030000003082000c102880c006200a4000030002200
  | 5 => 0x122011000000030440c0002988400000000810300000208818000021440c006280c40000000c510000000648800000032440c0064014406000000c103000002008000000014400006480c40000000811000010a01100000c01008000000102206000008c10300000600818000012440c000018020000000061000000a03100000003044000000188200000000610300000400818000032040c000001c2000000004100
  | 6 => 0x820510180041038800004298840000340412000008005100000850188000068804406000400a2000000004881800c5028800004081440000028062030019205100000060388000020814400003240a203001200710180000104400000881440600000c81000010802100000d0204800000010a2000020406203000a0011000008131080000208044060000084104000000288180085038800000200c4000030406200
  | 7 => 0x1a02010000051008800002881c406001440a20300182031018000023440c0002808400001000e200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x202010201050101040302020100
  | 5, 0 => 0x151402131201111001020f010b0e020201090d0c0b0a09020801060702010206
  | 5, 1 => 0x1252423012201210220011f14111e1d0b011c1b02060e1a0119180117160215
  | 5, 2 => 0x203830023736350112343332312621302f022e022d2c282b2a21291b28272621
  | 5, 3 => 0x3042380114410116020b1a36011f403f3e3034343d343c020b011901013b3a39
  | 5, 4 => 0x602493048011d4701341d3d4639452044010b360202212a3001431f01223e24
  | 5, 5 => 0x55545352510101262b50020b1f38211d020b204f4e4d344c0108354b064a0202
  | 5, 6 => 0x202025a1b2b0b1b593f580230301b02571a0b010b0101025601380201133001
  | 5, 7 => 0x355e02011401340f015d0134021e5d140901152f5c211b0134500b020f5b2602
  | 5, 8 => 0x6a0201690c440138683b671402663b346564633063620261600a0b0153015f21
  | 5, 9 => 0x144c3001026d020b1d2b415802023e6c64026b0b5d2c394802013b37021f213e
  | 5, 10 => 0x30307201023530713f025801623e70011901532101020119026f6b6e4c30120b
  | 5, 11 => 0x150b3e0b2e4036734102022a3462013435304a0202590136280b227002023002
  | 5, 12 => 0x78305746482b3e770b0238762c75014257385f46023402273402027426645220
  | 5, 13 => 0x2a3b38020b02021b7b351106027a01483e01360138020f016b0179300248343c
  | 5, 14 => 0x23002690260024101192c2167221b01200130256b01167d020b2e0701747c19
  | 5, 15 => 0x1022558824d14017a381f098180296a0b690b7102464c0276387f7e57250201
  | 5, 16 => 0x852a020171584d01282f5e58463215761b2902840245016a0221366001418368
  | 5, 17 => 0xb4d02652c21028a6302270289021b30153b01028812028748867f7430020a02
  | 5, 18 => 0xa8c7d0139014601347c4d761c2101753108015401114130278b291b3f010201
  | 5, 19 => 0x134027f7f0c1501015e1f2601320b02340175422e0b0138530279025558028b
  | 5, 20 => 0x20b8b484d265f027d2f300209341f3806582d02427401771221341f1f38488d
  | 5, 21 => 0x347530740184910187358e020a066f900b46023b02022c347a3045578f340b8e
  | 5, 22 => 0xb010b30930115423030020e014555301002376b1f3402020b92580a87140202
  | 5, 23 => 0x1101204f7a360170013008012e340902800902020194927d0b01260b632d0101
  | 5, 24 => 0x565502530245017f967a3434383b023f024d762d340201200255020295020b06
  | 5, 25 => 0x255020b6f680201631b2196020130343b140230243b4d77010b091e01340160
  | 5, 26 => 0x3b680198013b0609060102977602010b010b0102010b6821062202454c511601
  | 5, 27 => 0x3015210202390214879b0b010b643b012721349a1f394d99953f53010e0b2127
  | 5, 28 => 0x10b01153b300b6b020b01013421267621300a020b0230954c769c657637061c
  | 5, 29 => 0x300202715802585815689a162d0201802e2c013f01020145212a0112654d9d0b
  | 5, 30 => 0x5814973002020b2e9f6d304c0b5f6d9e
  | 6, 0 => 0x11502023002012101020b011f0b2121a4a30b6fa201a1970101a0142161540b
  | 6, 1 => 0xa2541faa210101654c5646025301a954a81014020ba556a202a7a602a5302102
  | 6, 2 => 0xae0bad5721021001026221026faca862010b026fab6fa9020aa6a85654026562
  | 6, 3 => 0xb56221627f56b4b26fb3b254b1621a62b00b020baf010183a8216f21a856012f
  | 6, 4 => 0xa80102a8a56f5621b73a215661584f1b020b0b0221a5b6010201a41aa26f0660
  | 6, 5 => 0x26f21670a02018a212101b902b8215654020156215061b6016f020154a2a421
  | 6, 6 => 0x211021626f2a02546fb415100a6f0b0202a96f341056a2ba4c0ba202a254a161
  | 6, 7 => 0x15f14ab6053bba46f5f2161726254a50b5302384c0156024c4ca234ab0260a4
  | 6, 8 => 0x19956610b46be0b540c16210c4c02a8bd10a92101620102ab290b38bc01a817
  | 6, 9 => 0xa20b6fa801010b620201a8015602c1ab02a20201c032a4bf010202022f016262
  | 6, 10 => 0x1a54ab163f2ca862c20b6221a5010201561a6b0a6f540b4c4ca101215301a802
  | 6, 11 => 0x24c35c3a20101a830020262a2220262a202b6306f62352154540b54ab219154
  | 6, 12 => 0x1c63bbe6b3020010b3e02b8021fc536a4a92101210162626e3b0101c40bba01
  | 6, 13 => 0x103034c7a80a0201021f024c6f01b0a302ab612fa401014c54604211bba254a3
  | 6, 14 => 0xa2e56023401021aad02620b01106c0ea1020256102121020279024c02010202
  | 6, 15 => 0x1001541a4c10a90221a54c546102a2c877014c6f46b0ab4c56a838530b214c58
  | 6, 16 => 0x1a621b80b002a8ab0bac4c02026258016f6f0b6fa5a1a8696156566fb6a310ad
  | 6, 17 => 0xa2010b616f0b0b0221c9b6015654bc2102a40b54a810aa0161b702215601ab02
  | 6, 18 => 0x5602481a02615602cb560b0201023ba9ca0bad012154614c0254010b3001ab0b
  | 6, 19 => 0xa29b64ca080210b616a564c88a40156021a4ca280624c6f250bbeaba9a10682
  | 6, 20 => 0x216fa832b7ccabbe626130c32f010b54020bbe8ba80101be4c62012130a9a54c
  | 6, 21 => 0x32102122211001a901a16f56a4100b560badb76361b30121544c021030024d30
  | 6, 22 => 0x27d0b62260b1acd6471a4020b3d7f091662212d21a8be46b0020202a861a362
  | 6, 23 => 0x30024c0b4c0b620ba302569754b6010b01a20b4c620201546202624c4c22a9a1
  | 6, 24 => 0xb03ea80b356f6f060b01545661512da2024c5421a24854b62002a32c104d6236
  | 6, 25 => 0x346b021521d02902a5100201a1cf21cc6138ce0b341a7554011a30547db03b54
  | 6, 26 => 0xba14c010216a802544c462e02024c0156ad65b5bb54024c320962a22f1e0b02
  | 6, 27 => 0xb35aaad22b0026f213e6121210b1aa114ab0ba5ce56023016140202c9013001
  | 6, 28 => 0xb64ca81001620235cc0261706a25a4304cb74c456f6f21aba2101062612ca256
  | 6, 29 => 0x4c0262a2630201626ba20b0154024810a24c0bd101a2ad02b862022162b4210b
  | 6, 30 => 0x2cc0161b8a3d3705f42a1a383023e6fa40102ada4a8a4610b92d20b2084a401
  | 6, 31 => 0x20b62d4ba95b858214ca94ca210b64c0b0ba854100b301a6402ab02010b1510
  | 6, 32 => 0xab6101a95735a2b024012202a3012cd7ab546a026fbb02d6d501020b65019402
  | 6, 33 => 0x6fa1cc026b024c5461a101abb30202ce620ada010201d902023061a110d80b3b
  | 6, 34 => 0x886a010102b3700b0b02011002b7b721ab4cdb010b0b71022121b7547d4c0101
  | 6, 35 => 0xa602566fa1a25f4cce0221bea26221a14c024d3062b302015453a54861b80256
  | 6, 36 => 0x6f4c54ababb65654626b6156a34502ab3b620f7d350b02a2015601023a9630dc
  | 6, 37 => 0x546f63de0b546f62cc544cc9a31d4ddd01010bb010aa21020b21011ab301be61
  | 6, 38 => 0x3454011aab1f544521a201ce613e15abdf4cbb45210b54629256020b02626262
  | 6, 39 => 0xb31a010263a92110a35438544c3402020b1954a9ceb70206019e0101020b5301
  | 6, 40 => 0xa20bab0b560b4c210b5461aaa17da430544c026f4c210b016102a506564062a8
  | 6, 41 => 0xb020b2160a9021454544c02b3ad0121abe00b0101240b6fa165025401412130
  | 6, 42 => 0x62a2210b7a5402304c63e221ad020b01a43b56a43f01024c214cbe6202e1d245
  | 6, 43 => 0x1acbc02e40b01214cb354210b0b3054a35754214c02975e5f01e32130a90162
  | 6, 44 => 0x6a215421a01010ceb30b0921626f30ce024c30a36397620b014c58ad6214301c
  | 6, 45 => 0x4c4c0202024d30e72121e6626221580b0ba30621b3e539026fad0b0b36
  | 7, 0 => 0xab02a5b32121b6a8212121a90bbc210ba602a60ba821ad012121021a0b21210b
  | 7, 1 => 0xb0b0b0b102101a8bb0b0ba821a9a662215421211aa20b1a210b0b0b0bb62121
  | 7, 2 => 0x610b0b2102c902ab02620b10a8560b21ab6fbe210b4c02a3616f54215621b70b
  | 7, 3 => 0xb61b80b300b21b76f54010bad0b104cab0b2110210bb00b4c0b540b216faaa4
  | 7, 4 => 0xbbe4c0bbb3010b002ce0b0b4c61b7a801b70162a5300b1021a14c0b020b4cad
  | 7, 5 => 0xb054b30b210bb8010b010b54a2a1214cb8a3a40b4c210bb05630aa54622130b7
  | 7, 6 => 0x21a3210b6221a10b21a1b00b21ce0156540bcea9be210b0bad214c0b0bce0b30
  | 7, 7 => 0xb3212121210b21216f2121a42156620bb36221212121300b21bbb321300bb202
  | 7, 8 => 0x622102
  | 8, 0 => 0x2121210b0b0b21
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_58 roots_58 7 s ws hint
  | 1 => checkCutEntry dom_22 roots_22 4 s ws hint
  | 2 => checkCutEntry dom_28 roots_28 4 s ws hint
  | 3 => checkCutEntry dom_30 roots_30 7 s ws hint
  | 4 => checkCutEntry dom_26 roots_26 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_62 == dom_62) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 70 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 64 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 70 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 (range_split z4_48 z4_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 208 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_208 : ∀ i, 208 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_224 : ∀ i, 224 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 272 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_272 : ∀ i, 272 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_288 : ∀ i, 288 ≤ i → i < 304 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_304 : ∀ i, 304 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_320 : ∀ i, 320 ≤ i → i < 336 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_336 : ∀ i, 336 ≤ i → i < 352 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_352 : ∀ i, 352 ≤ i → i < 368 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_368 : ∀ i, 368 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 400 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_400 : ∀ i, 400 ≤ i → i < 416 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_416 : ∀ i, 416 ≤ i → i < 432 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_432 : ∀ i, 432 ≤ i → i < 448 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_448 : ∀ i, 448 ≤ i → i < 464 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_464 : ∀ i, 464 ≤ i → i < 480 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_480 : ∀ i, 480 ≤ i → i < 496 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_496 : ∀ i, 496 ≤ i → i < 512 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_512 : ∀ i, 512 ≤ i → i < 528 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_528 : ∀ i, 528 ≤ i → i < 544 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_544 : ∀ i, 544 ≤ i → i < 560 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_560 : ∀ i, 560 ≤ i → i < 576 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_576 : ∀ i, 576 ≤ i → i < 592 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_592 : ∀ i, 592 ≤ i → i < 608 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_608 : ∀ i, 608 ≤ i → i < 624 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_624 : ∀ i, 624 ≤ i → i < 640 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_640 : ∀ i, 640 ≤ i → i < 656 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_656 : ∀ i, 656 ≤ i → i < 672 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_672 : ∀ i, 672 ≤ i → i < 688 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_688 : ∀ i, 688 ≤ i → i < 704 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_704 : ∀ i, 704 ≤ i → i < 720 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_720 : ∀ i, 720 ≤ i → i < 736 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_736 : ∀ i, 736 ≤ i → i < 752 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_752 : ∀ i, 752 ≤ i → i < 768 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_768 : ∀ i, 768 ≤ i → i < 784 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_784 : ∀ i, 784 ≤ i → i < 800 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_800 : ∀ i, 800 ≤ i → i < 816 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_816 : ∀ i, 816 ≤ i → i < 832 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_832 : ∀ i, 832 ≤ i → i < 848 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_848 : ∀ i, 848 ≤ i → i < 864 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_864 : ∀ i, 864 ≤ i → i < 880 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_880 : ∀ i, 880 ≤ i → i < 896 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_896 : ∀ i, 896 ≤ i → i < 912 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_912 : ∀ i, 912 ≤ i → i < 928 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_928 : ∀ i, 928 ≤ i → i < 944 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_944 : ∀ i, 944 ≤ i → i < 960 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_960 : ∀ i, 960 ≤ i → i < 976 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_976 : ∀ i, 976 ≤ i → i < 992 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_992 : ∀ i, 992 ≤ i → i < 1008 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1024 : ∀ i, 1024 ≤ i → i < 1034 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 1024 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1034 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112))) (range_split (range_split (range_split z5_128 z5_144) (range_split z5_160 z5_176)) (range_split (range_split z5_192 z5_208) (range_split z5_224 z5_240)))) (range_split (range_split (range_split (range_split z5_256 z5_272) (range_split z5_288 z5_304)) (range_split (range_split z5_320 z5_336) (range_split z5_352 z5_368))) (range_split (range_split (range_split z5_384 z5_400) (range_split z5_416 z5_432)) (range_split (range_split z5_448 z5_464) (range_split z5_480 z5_496))))) (range_split (range_split (range_split (range_split (range_split z5_512 z5_528) (range_split z5_544 z5_560)) (range_split (range_split z5_576 z5_592) (range_split z5_608 z5_624))) (range_split (range_split (range_split z5_640 z5_656) (range_split z5_672 z5_688)) (range_split (range_split z5_704 z5_720) (range_split z5_736 z5_752)))) (range_split (range_split (range_split (range_split z5_768 z5_784) (range_split z5_800 z5_816)) (range_split (range_split z5_832 z5_848) (range_split z5_864 z5_880))) (range_split (range_split (range_split z5_896 z5_912) (range_split z5_928 z5_944)) (range_split (range_split z5_960 z5_976) (range_split z5_992 (range_split z5_1008 z5_1024)))))))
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
private theorem z6_192 : ∀ i, 192 ≤ i → i < 208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_208 : ∀ i, 208 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_224 : ∀ i, 224 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_256 : ∀ i, 256 ≤ i → i < 272 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_272 : ∀ i, 272 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 304 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_304 : ∀ i, 304 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_320 : ∀ i, 320 ≤ i → i < 336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_336 : ∀ i, 336 ≤ i → i < 352 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_352 : ∀ i, 352 ≤ i → i < 368 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_368 : ∀ i, 368 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 400 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_400 : ∀ i, 400 ≤ i → i < 416 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_416 : ∀ i, 416 ≤ i → i < 432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_432 : ∀ i, 432 ≤ i → i < 448 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_448 : ∀ i, 448 ≤ i → i < 464 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_464 : ∀ i, 464 ≤ i → i < 480 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_480 : ∀ i, 480 ≤ i → i < 496 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_496 : ∀ i, 496 ≤ i → i < 512 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_512 : ∀ i, 512 ≤ i → i < 528 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_528 : ∀ i, 528 ≤ i → i < 544 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_544 : ∀ i, 544 ≤ i → i < 560 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_560 : ∀ i, 560 ≤ i → i < 576 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_576 : ∀ i, 576 ≤ i → i < 592 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_592 : ∀ i, 592 ≤ i → i < 608 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_608 : ∀ i, 608 ≤ i → i < 624 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_624 : ∀ i, 624 ≤ i → i < 640 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_640 : ∀ i, 640 ≤ i → i < 656 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_656 : ∀ i, 656 ≤ i → i < 672 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_672 : ∀ i, 672 ≤ i → i < 688 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_688 : ∀ i, 688 ≤ i → i < 704 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_704 : ∀ i, 704 ≤ i → i < 720 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_720 : ∀ i, 720 ≤ i → i < 736 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_736 : ∀ i, 736 ≤ i → i < 752 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_752 : ∀ i, 752 ≤ i → i < 768 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_768 : ∀ i, 768 ≤ i → i < 784 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_784 : ∀ i, 784 ≤ i → i < 800 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_800 : ∀ i, 800 ≤ i → i < 816 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_816 : ∀ i, 816 ≤ i → i < 832 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_832 : ∀ i, 832 ≤ i → i < 848 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_848 : ∀ i, 848 ≤ i → i < 864 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_864 : ∀ i, 864 ≤ i → i < 880 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_880 : ∀ i, 880 ≤ i → i < 896 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_896 : ∀ i, 896 ≤ i → i < 912 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_912 : ∀ i, 912 ≤ i → i < 928 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_928 : ∀ i, 928 ≤ i → i < 944 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_944 : ∀ i, 944 ≤ i → i < 960 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_960 : ∀ i, 960 ≤ i → i < 976 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_976 : ∀ i, 976 ≤ i → i < 992 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_992 : ∀ i, 992 ≤ i → i < 1008 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1200 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1216 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 (range_split z6_192 z6_208))) (range_split (range_split z6_224 z6_240) (range_split z6_256 (range_split z6_272 z6_288))))) (range_split (range_split (range_split (range_split z6_304 z6_320) (range_split z6_336 z6_352)) (range_split (range_split z6_368 z6_384) (range_split z6_400 (range_split z6_416 z6_432)))) (range_split (range_split (range_split z6_448 z6_464) (range_split z6_480 (range_split z6_496 z6_512))) (range_split (range_split z6_528 z6_544) (range_split z6_560 (range_split z6_576 z6_592)))))) (range_split (range_split (range_split (range_split (range_split z6_608 z6_624) (range_split z6_640 z6_656)) (range_split (range_split z6_672 z6_688) (range_split z6_704 (range_split z6_720 z6_736)))) (range_split (range_split (range_split z6_752 z6_768) (range_split z6_784 (range_split z6_800 z6_816))) (range_split (range_split z6_832 z6_848) (range_split z6_864 (range_split z6_880 z6_896))))) (range_split (range_split (range_split (range_split z6_912 z6_928) (range_split z6_944 z6_960)) (range_split (range_split z6_976 z6_992) (range_split z6_1008 (range_split z6_1024 z6_1040)))) (range_split (range_split (range_split z6_1056 z6_1072) (range_split z6_1088 (range_split z6_1104 z6_1120))) (range_split (range_split z6_1136 z6_1152) (range_split z6_1168 (range_split z6_1184 z6_1200)))))))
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
private theorem z7_256 : ∀ i, 256 ≤ i → i < 263 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 256 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 263 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 (range_split z7_240 z7_256)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 18 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 2 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 18 → Z 8 i = true := (range_split z8_0 z8_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_62 goal_62 := by
    have h0 : isConstB dom_62 goal_62 = false := by decide +kernel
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

end S_62

theorem low_62 : Lower dom_62 roots_62 goal_62 10 := S_62.noCircuit

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaa, 24, 25)] (by decide +kernel) (by decide +kernel) low_62

def target (x : Fin 6 → Bool) : Bool := (18432370222922731279 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 5]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [10, 11]⟩, ⟨.and, [13, 12]⟩, ⟨.not, [7]⟩, ⟨.or, [15, 14]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = goal_63 &&& dom_63 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_63.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_63 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = goal_63 &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hncT : ¬ IsConst dom_63 goal_63 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hwsD
  have hL := low_63 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_128985__k11_aux

theorem PEqualNP.Outside.V_meta_128985__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432370222922731279 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432370222922731279 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128985__k11_aux.upper, PEqualNP.Outside.V_meta_128985__k11_aux.lower⟩
