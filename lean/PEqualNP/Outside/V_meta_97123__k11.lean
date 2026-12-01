import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_97123__k11_aux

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

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x13ff77ff13ff77ff13ff77ff13ff77ff13ff77ff13ff77ff13ff77ff13ff77ff
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_87 : Nat := 0xff00ff0000000000ff00ff
def goal_87 : Nat := 0x1f1f7f7f1f1f7f7fffffffffffffffff1f1f7f7f1f1f7f7fffffffffffffffff
def roots_87 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x131f575f13ff77ff131f575f13ff77ff131f575f13ff77ff131f575f13ff77ff
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0x131f777f131f777f13ff77ff13ff77ff131f777f131f777f13ff77ff13ff77ff
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0x575f575f777f777f575f575f77ff77ff575f575f777f777f575f575f77ff77ff
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0x1f1f5f5f1f1f7f7f1f1f5f5fffffffff1f1f5f5f1f1f7f7f1f1f5f5fffffffff
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x131f575f131f777f131f575f13ff77ff131f575f131f777f131f575f13ff77ff
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_31
def pairsG : List (Nat × Nat) := [(11, 3), (15, 7), (11, 9), (11, 10), (26, 10), (15, 13), (29, 13), (15, 14), (30, 14), (26, 18), (27, 19), (29, 21), (30, 22), (31, 23), (26, 24), (27, 25), (29, 25), (29, 28), (30, 28)]
def r1sG : List Nat := [11, 15, 11, 11, 26, 15, 29, 15, 30, 26, 27, 29, 30, 31, 26, 27, 29, 29, 30]
def r2sG : List Nat := [3, 7, 9, 10, 10, 13, 13, 14, 14, 18, 19, 21, 22, 23, 24, 25, 25, 28, 28]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [34218524738307]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 5
  | 5 => 10
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb5b68f559e1df9d23fddde72079a6613039c1680
  | 5, 0 => 0xea902df2b123b1589a98d01992b4184b59ebe1ec599be9b226fc623b24f7b8671f16380d14e17f6b
  | 6, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa00f000f000cc00cc00aaaaaaaaffff0000ff00ff00cccccccca8a8a8a8
  | 0, 1 => 0xfcfcfcfc333333330f0f0f0fa0a0a0a055555555ff000000fc00fc00f0f0f0f0
  | 0, 2 => 0xff00ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x5202741a42441a0a74198a44188204
  | 5, 0, 0 => 0x680920a3120a45189e1228c482394623048a31048d512901228c412314624048a31202b5
  | 6, 0, 0 => 0x3120245
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x759dfce78a7bdfbacefffea1ffffe7bdfbacef
  | 0, 1 => 0xffffec2100630eb28e28a621ffd43fffff39e2
  | 0, 2 => 0x0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x300c98078000cc1ac67ffc01f07f01bcd82c63
  | 0, 1 => 0xc7ff7f2190e30e82862ca731f000300fc639e2
  | 0, 2 => 0x3e03
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 19 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 19 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_31 goal_31 := by
    have h0 : isConstB dom_31 goal_31 = false := by decide +kernel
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

end S_31

theorem low_31 : Lower dom_31 roots_31 goal_31 7 := S_31.noCircuit

namespace S_87
def pairsG : List (Nat × Nat) := [(71, 7), (85, 21), (86, 22), (87, 23), (71, 67), (71, 69), (85, 69), (71, 70), (86, 70), (85, 81), (86, 82), (87, 83), (85, 84), (86, 84)]
def r1sG : List Nat := [71, 85, 86, 87, 71, 71, 85, 71, 86, 85, 86, 87, 85, 86]
def r2sG : List Nat := [7, 21, 22, 23, 67, 69, 69, 70, 70, 81, 82, 83, 84, 84]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [96032633849607]
def xsM : List Nat := roots_87.map (· &&& dom_87)
def goalM : Nat := goal_87 &&& dom_87
def NN : Nat → Nat
  | 3 => 1
  | 4 => 8
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x5b17429a
  | 4, 0 => 0xccc06e39c0358422970c7f176377dbdd62901f2d58c4e8b32fce97f51c832616
  | 5, 0 => 0xccc06e39a038f174547060454d8c643936f05f182c3d6bee1b22af73
  | 6, 0 => 0xa038f174
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa000a00000000000a000a0cc00cc0000000000cc00ccc000c00000000000c000c0aa00aa0000000000aa00aaf000f00000000000000000ff00000000000000ff0000c000c00000000000000000a000a00000000000000000
  | 0, 1 => 0xf000000000000000f00000ff00ff00000000000000000f000f0000000000ff00ffcc00cc00000000000000005500550000000000550055f000f00000000000f000f0ff00000000000000000000aa00aa0000000000000000
  | 0, 2 => 0xf000f00000000000f000f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x8203
  | 4, 0, 0 => 0x118834688c445112c4119634519284118e34118604114834
  | 5, 0, 0 => 0x4620d04a311ca23120e51188e1a89465b944a31dcaa7988e5
  | 6, 0, 0 => 0x25188e5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 88 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x6beedbdb6f5afbfffff4eb6f5afb
  | 0, 1 => 0xfd3bfff0002dbd9413ffffd39afb
  | 0, 2 => 0x0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1acd9d0634a7bc783e0e0600060
  | 0, 1 => 0xc03bff0387cd90d6131eff800a70
  | 0, 2 => 0xe10
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_87 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_87 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_87 == dom_87) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_87 goalM u ys) : RunD dom_87 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_87 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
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
  scr dom_87 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_87 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_87 roots_87 goal_87 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_87 goal_87 := by
    have h0 : isConstB dom_87 goal_87 = false := by decide +kernel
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

end S_87

theorem low_87 : Lower dom_87 roots_87 goal_87 7 := S_87.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(11, 3), (37, 5), (15, 7), (39, 7), (11, 9), (11, 10), (26, 10), (15, 13), (29, 13), (45, 13), (15, 14), (30, 14), (26, 18), (27, 19), (29, 21), (53, 21), (30, 22), (54, 22), (31, 23), (55, 23), (26, 24), (27, 25), (29, 25), (29, 28), (30, 28), (37, 33), (39, 35), (43, 35), (37, 36), (39, 38), (54, 38), (43, 41), (45, 41), (43, 42), (58, 42), (45, 44), (47, 46), (62, 46), (53, 49), (54, 50), (58, 50), (55, 51), (59, 51), (53, 52), (54, 52), (58, 56), (59, 57), (61, 57), (61, 60), (62, 60)]
def r1sG : List Nat := [11, 37, 15, 39, 11, 11, 26, 15, 29, 45, 15, 30, 26, 27, 29, 53, 30, 54, 31, 55, 26, 27, 29, 29, 30, 37, 39, 43, 37, 39, 54, 43, 45, 43, 58, 45, 47, 62, 53, 54, 58, 55, 59, 53, 54, 58, 59, 61, 61, 62]
def r2sG : List Nat := [3, 5, 7, 7, 9, 10, 10, 13, 13, 13, 14, 14, 18, 19, 21, 21, 22, 22, 23, 23, 24, 25, 25, 28, 28, 33, 35, 35, 36, 38, 38, 41, 41, 42, 42, 44, 46, 46, 49, 50, 50, 51, 51, 52, 52, 56, 57, 57, 60, 60]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [34218524738307]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 4
  | 6 => 42
  | 7 => 30
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe756418fe1c6f3cf74e05fdb630292db
  | 6, 0 => 0xfdf4a2a0f99e9bb1ecdb2a90ebed4b1ae4e004dedb2c04c2daaf4034cf352890cdef7705cad7f953c9ac6cdec060a091bebd2cbbbd15572db0b62913a8fc36118ef463db8c0b847c8b02f43888ad1ada84fccbd184689b4d764d3db560c081b75d3edab75ac80da443cfd02243a4ce573d7b1e3a3cc117773387c5c430b17a1b2bdf030a2ad82ba323a42b1a21f40ce02039fdd71ae55435178028050feca8e60eccb7400ae213d9
  | 7, 0 => 0xf9554771f92dd199f61649e1eab44034d43a869fc68acfd0c43bc065c0a94172c02871deba47a138b749d50ab158ad0fb03b1c5fa42346309437159c8ff96af68f8b65ae8302b3d677cbd18262a89ff744efaef6448b58423ef2c9303e51fe3b3d084ce73ba45360242a74e0196926bf17a485a0167ebc1d
  | 8, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccccccccccccccccffcc0000ffcc0000cc00cc00cc00cc00ffffffff00000000ff00cc00ff00cc00f0f0f0f0f0f0f0f0cccc0000cccc0000aaaaaaaaaaaaaaaa
  | 0, 1 => 0xeeeeeeeeeeeeeeee8888888888888888a8a8a8a8a8a8a8a8ff000000ff000000cccccc00cccccc00ffff0000ffff0000ff00ff00ff00ff00f0f0f0f0f0000000
  | 0, 2 => 0xaaa0aaa0aaa0aaa03333333333333333ee00ee00ee00ee000f0f0f0f0f0f0f0f0000ffff0000fffffffff0f0fffff0f0f0f00000f0f00000f0f0a0a0f0f0a0a0
  | 0, 3 => 0xff00aa00ff00aa00ffffaaaaffffaaaaaaaa0000aaaa000000ff00ff00ff00fffc00fc00fc00fc00ffffff00ffffff00fcf0fcf0fcf0fcf0fff00000fff00000
  | 0, 4 => 0xf000f000f000f000ffffffff0f0f0f0fccc0ccc0ccc0ccc0ffffffffff0000005555555555555555fafafafafafafafaa0a0a0a0a0a0a0a0eeee0000eeee0000
  | 0, 5 => 0xffffffffcc00cc00ffff8888ffff8888fcfcfcfcfcfcfcfcc0c0c0c0c0c0c0c0ffaaffaaffaaffaaaa00aa00aa00aa00ffffccccffffccccfff0fff0fff0fff0
  | 0, 6 => 0xcccc8888cccc8888e0e0e0e0e0e0e0e0ffccffccffccffcceeeeaaaaeeeeaaaafcfc0000fcfc0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x10c08b014a2481c0510608501440c20405
  | 6, 0, 0 => 0x10a08059c610a7c21c0611e2421dd61021c0713610a6c21c0611a3021c0610a2591c061182421c0610a2421d7610a240594610a0951c061091c051361122511c0610a2501c0610a2423ce610a2421cd6
  | 6, 0, 1 => 0x12e2421c0610a26db00610aac21ea6129242040610aa271c0610a2478d4698a2421c0610a2428d6610a242940690a2421c061090878d361062421c0610a2621e1610a1c051c61090a01c0610a2422c06
  | 6, 0, 2 => 0x109080593698a247014610a242d00610a2731c0610a0c21c0610ac82140610a242c476109c021c06bca2421c0610a0878dc6
  | 7, 0, 0 => 0x10a2421c085c42890911c0710a26208701c428908702a710aa0908701c4289087016710a2421ec01c428908700e712928908701c010a2421e3610a2421c051c42ab2421c0711e28908701c4289087023710a24c08701c42890870137
  | 7, 0, 1 => 0x10a2421c101c4289b421c070042821c071842b22421c070042891c051842890a71c0710a2421c075c4289087140711228908701c428908f1c07004289080598428908701c70042421c04d8468a2421c07
  | 8, 0, 0 => 0x10a2421c06
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x9dedbb4fcf3f7f7a441ff7940994da24d4f3d7fffffe0a820af94da27d5f7d79af977cfcf8e9de9104fce101ce5bbeece7bf
  | 0, 1 => 0xffffffffffffc4612ac2c24bd7396efbb39effe52401f579409dedb24fcf3d7ffe441fff940f94fe27d5ffd79af977cfcb0a
  | 0, 2 => 0x7396efbb39efd884912c0c302f94fe27d5ffd46506883030710006ef8001afffffd77ffffcee6b81073f24039af977cfcf8e
  | 0, 3 => 0xf94fe27d5ffd7ffffffffffff7390003b384001ac0760a800af94fe27d5ffd7ffffc9fffff5fffffffffffffffe441fff940
  | 0, 4 => 0xe00e407153e13fffffe3ab27b9dedbb4fcf3f7fffffffffb4a8c691044c6103defbffefefbf62964db331e3bffe441fff940
  | 0, 5 => 0xffffffcfefbfffff6edfffdfdffffffffffffe12b0650f0c8cfbdfefff7fffdc41b88e467b5fffdbb7fff7f7ffffffffffff
  | 0, 6 => 0x277b6ed3f3cfde6be5df3f3e3bf7bfedff7ffdfffffffffffffffe441fff940
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1ed9b03cf1b7e78001ff3000000d800003183fffffe000000f80d807c031831838718fcf8e01e00003cc000c6418e6ce39f
  | 0, 1 => 0x31fdfb9bffffc06000c0c200d0180030338e3fe00001f0000001ed8003cf183ffc001fff000f80fe07c03fc3183871800000
  | 0, 2 => 0x3000601b30e7bf84993f0c392300de01803fc0e7c78e703071000fff8003ffffff871ffff8ec6000063f00031800018fc38e
  | 0, 3 => 0xf800607c00e43ffc18ffff39f3190001b380001fc07e0ff00fc00f806003f83ffff81fffff0c60f9c63f3fbbf80001ffc000
  | 0, 4 => 0xc00e006003e03fffffe703071000d9803c31b3fffffff00000ce6f9c64c7183de79ffefef9f0000000330e38c7c0006ff000
  | 0, 5 => 0xffffff8003183ffc00dfff00dc7ef9f63fffbc0030600f0c0cf99fe3ff3bffcc00180600390fffd9b7fff1b7f83ff1ffcffe
  | 0, 6 => 0x7800c0f300d000c1803f3e3be7bfedff3ffd31f0639bfce7f1f80018ff000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 53 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 53 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 53 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 53 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 3
  | 6 => 21
  | 7 => 14
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xde548756a2a79c0d06fa3941
  | 6, 0 => 0xf38a0ecfec7b5624cca04516cc3c097fc2d474bf99fd434d979421728e6a85208a7a9a9d7a98c0657a92380069904ec967a98919636bde7358bcfd233c394efb3bcc4b8e34bd92e3325683a61658ec56107ac064
  | 7, 0 => 0xfe971ab2ee12c54de5f2c308c708d5a6bc1d1430b40748eea5d0888ea0e1879569904ec95d017f514e31041e46d95771358f846f19570811
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x140214802284290035085200
  | 6, 0 => 0x6100000242000021440000000000000210000190200000000000000000000000000001c200000084000000000000801000021020000028400000000000006100000242000003840000000000000a100
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31 roots_31 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 42 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 42 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 30 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 30 → Z 7 i = true := (range_split z7_0 z7_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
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

end S_63

theorem low_63 : Lower dom_63 roots_63 goal_63 9 := S_63.noCircuit

namespace S_95
def pairsG : List (Nat × Nat) := [(11, 3), (15, 7), (71, 7), (11, 9), (11, 10), (26, 10), (15, 13), (29, 13), (15, 14), (30, 14), (26, 18), (27, 19), (29, 21), (85, 21), (30, 22), (86, 22), (31, 23), (87, 23), (26, 24), (27, 25), (29, 25), (29, 28), (30, 28), (71, 67), (75, 67), (71, 69), (85, 69), (71, 70), (86, 70), (75, 73), (75, 74), (90, 74), (79, 77), (93, 77), (79, 78), (94, 78), (85, 81), (86, 82), (90, 82), (87, 83), (91, 83), (85, 84), (86, 84), (90, 88), (91, 89), (93, 89), (93, 92), (94, 92)]
def r1sG : List Nat := [11, 15, 71, 11, 11, 26, 15, 29, 15, 30, 26, 27, 29, 85, 30, 86, 31, 87, 26, 27, 29, 29, 30, 71, 75, 71, 85, 71, 86, 75, 75, 90, 79, 93, 79, 94, 85, 86, 90, 87, 91, 85, 86, 90, 91, 93, 93, 94]
def r2sG : List Nat := [3, 7, 7, 9, 10, 10, 13, 13, 14, 14, 18, 19, 21, 21, 22, 22, 23, 23, 24, 25, 25, 28, 28, 67, 67, 69, 69, 70, 70, 73, 74, 74, 77, 77, 78, 78, 81, 82, 82, 83, 83, 84, 84, 88, 89, 89, 92, 92]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [34218524738307]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 5 => 2
  | 6 => 16
  | 7 => 14
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x78329ec9639856f0
  | 6, 0 => 0xdc60e246baaba8f4a7c2754f9c06560972f21ec06db588ec5c01bfb557c1dafd533aeb8442d5407041e9521b35eac25c2e6b3fd013f27ec211cf43e61081a2b4
  | 7, 0 => 0xfe90c564a3407d8c981c673a91cea01a8d056f3f681b177264d78d5f59870de039b48ded315bc645305b944b263adc022045feb61a9ed4b0
  | 8, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa00000000aaaaaaaacccc000000000000cccc0000aaaa888800000000aaaa8888ff00ff0000000000ff00ff00f0f0f0f000000000f0f0f0f0cccc888800000000cccc8888aaaa000000000000aaaa0000ffffffff0000000000000000
  | 0, 1 => 0xfffff0f000000000fffff0f0f0f0000000000000f0f00000e0e0e0e000000000e0e0e0e0eeeeeeee00000000eeeeeeee888888880000000088888888cccccccc00000000cccccccca8a8a8a800000000a8a8a8a8ffff000000000000ffff0000
  | 0, 2 => 0x5555555500000000555555550000ffff000000000000ffffffffaaaa00000000ffffaaaaffff888800000000ffff8888ffffffff000000000f0f0f0ff0f0a0a000000000f0f0a0a03333333300000000333333330f0f0f0f000000000f0f0f0f
  | 0, 3 => 0xfcfcfcfc00000000fcfcfcfcc0c0c0c000000000c0c0c0c0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x833140a4188205
  | 6, 0, 0 => 0x411578019041de2064133838190451e70620d57b01aa41a8206a106a3819041a8f364124a3819043c6006791ca3819046a8e064106a2819041b16064106a481904188e06
  | 7, 0, 0 => 0x820cf103208351e2070208355c0c820d47b81d041a8f003a08351d6074132351c0e820dca381de820d4703a08351c2074106ac1c0e820d8a381c08228f00355041a8e07
  | 8, 0, 0 => 0x1041a8e06
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 39
  | 8 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x73976fbb39df9de8904fce2073976fbb39dff94fe17d5ffbe6bf1ef3f3c69dedfbcfcf7f7392043b3880ffffff82a004
  | 0, 1 => 0xffff9effffe6e6ba1473f280e6bf1ef3f3c6ffffffffffff11856b8b095f9dedfbcfcf7f73976fbb39dffffa947ffea0
  | 0, 2 => 0x8c689044c62000056b80015fffffffffffffffffffffffffffffff8eac3de6bf1ef3f3c66212043030801940e10c0c39
  | 0, 3 => 0xffffffffffff84ad1ac3c346
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3193279b38cf01e00003cc003190019b3807f80fe07c03f8c60f1e63f3c601e00183cc073190001b3800ffffff800000
  | 0, 1 => 0xffff1e7fffc6c6000063f000000f1e03f3c631ffff9bffff01800183080701ecd983cf370183078338c7fff0007ffc00
  | 0, 2 => 0xce6cd864c730000fff8003fffff327fffccffff001fffc07ffffff9c0c39c6030663f0c6fe13267c30c839f0e19c0c39
  | 0, 3 => 0xc7efdfe3fff7000c1803c306
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 26 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 26 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 26 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 26 then wireAt i else 0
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
  | 5 => 1
  | 6 => 22
  | 7 => 21
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x548fa91c
  | 6, 0 => 0xebd25177eab85ae7dc0183aaca1d1825c9032195c819a5d8c3a46f97b9a2527ca9a734dda6646c869c0e13db97ed192a848c29c16eca75c563a8b9fb628ec36b5683237b524c8d823ff00e5c36d20b0d3178bb00307215ee
  | 7, 0 => 0xfa27f0cbefc707c4e63e0d27de7714cddd0337f1dc0183aadbe94161d6cbe2acb94a8c52b146d476abd398e1a78dd66ba673dfdb83d52acc7fb0708f755dd770635a9ce34bba73750ab1a8840837428402700567
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x54085200
  | 6, 0 => 0x50800000a101000000020001840000030808000a1000010a20000028404000000080006100000000020001840400000000000000100004200000084040000000000801000000420000000000000108080000000
  | 7, 0 => 0x100000002000000040000000000000000000000200000004000000000000000000000020000000400000000000000100000000000000000000000800000000000000200000004000000080000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31 roots_31 7 s ws hint
  | 1 => checkCutEntry dom_87 roots_87 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_87 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_95 == dom_95) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 14 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_95 goal_95 := by
    have h0 : isConstB dom_95 goal_95 = false := by decide +kernel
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

end S_95

theorem low_95 : Lower dom_95 roots_95 goal_95 9 := S_95.noCircuit

namespace S_111
def pairsG : List (Nat × Nat) := [(11, 3), (37, 5), (15, 7), (39, 7), (71, 7), (11, 9), (11, 10), (15, 13), (45, 13), (15, 14), (37, 33), (39, 35), (43, 35), (37, 36), (39, 38), (43, 41), (45, 41), (43, 42), (45, 44), (47, 46), (71, 67), (75, 67), (71, 69), (101, 69), (71, 70), (75, 73), (75, 74), (79, 77), (109, 77), (79, 78), (101, 97), (103, 99), (107, 99), (101, 100), (103, 102), (107, 105), (109, 105), (107, 106), (109, 108), (111, 110)]
def r1sG : List Nat := [11, 37, 15, 39, 71, 11, 11, 15, 45, 15, 37, 39, 43, 37, 39, 43, 45, 43, 45, 47, 71, 75, 71, 101, 71, 75, 75, 79, 109, 79, 101, 103, 107, 101, 103, 107, 109, 107, 109, 111]
def r2sG : List Nat := [3, 5, 7, 7, 7, 9, 10, 13, 13, 14, 33, 35, 35, 36, 38, 41, 41, 42, 44, 46, 67, 67, 69, 69, 70, 73, 74, 77, 77, 78, 97, 99, 99, 100, 102, 105, 105, 106, 108, 110]
def mpG : Nat := 0xffffffffff
def pool6G : List Nat := [122524394521347]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ffff00000000ff000000ff000000ff000000ff00f0f00000f0f00000f0f00000f0f0cccc0000cccc0000cccc0000ccccaaaa0000aaaa0000aaaa0000aaaaffff0000ffff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 112 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffd08ffd0af93e2f93e5d6f9dd6f9eadaf7adafdfffffffffffffff00010
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc00ffc00f83e0f83e0c639cc639ea5a53a5a5d19daf19dbffffff00000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 40 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 40 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_111 == dom_111) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_111 goalM u ys) : RunD dom_111 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_111 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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
  scr dom_111 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_111 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_111 roots_111 goal_111 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_111 goal_111 := by
    have h0 : isConstB dom_111 goal_111 = false := by decide +kernel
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

end S_111

theorem low_111 : Lower dom_111 roots_111 goal_111 7 := S_111.noCircuit

theorem low_119 : Lower dom_119 roots_119 goal_119 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff0000000000ff00ff00000000, 5, 37)] (by decide +kernel) (by decide +kernel) low_87

namespace S_127
def pairsG : List (Nat × Nat) := [(11, 3), (37, 5), (15, 7), (39, 7), (71, 7), (11, 9), (11, 10), (26, 10), (15, 13), (29, 13), (45, 13), (15, 14), (30, 14), (26, 18), (27, 19), (29, 21), (53, 21), (85, 21), (30, 22), (54, 22), (86, 22), (31, 23), (55, 23), (87, 23), (26, 24), (27, 25), (29, 25), (29, 28), (30, 28), (37, 33), (39, 35), (43, 35), (37, 36), (39, 38), (54, 38), (43, 41), (45, 41), (43, 42), (58, 42), (45, 44), (47, 46), (62, 46), (53, 49), (54, 50), (58, 50), (55, 51), (59, 51), (53, 52), (54, 52), (58, 56), (59, 57), (61, 57), (61, 60), (62, 60), (71, 67), (75, 67), (71, 69), (85, 69), (101, 69), (71, 70), (86, 70), (75, 73), (75, 74), (90, 74), (79, 77), (93, 77), (109, 77), (79, 78), (94, 78), (85, 81), (86, 82), (90, 82), (87, 83), (91, 83), (85, 84), (86, 84), (90, 88), (91, 89), (93, 89), (93, 92), (94, 92), (101, 97), (103, 99), (107, 99), (101, 100), (103, 102), (118, 102), (107, 105), (109, 105), (107, 106), (122, 106), (109, 108), (111, 110), (126, 110), (117, 113), (118, 114), (122, 114), (119, 115), (123, 115), (117, 116), (118, 116), (122, 120), (123, 121), (125, 121), (125, 124), (126, 124)]
def r1sG : List Nat := [11, 37, 15, 39, 71, 11, 11, 26, 15, 29, 45, 15, 30, 26, 27, 29, 53, 85, 30, 54, 86, 31, 55, 87, 26, 27, 29, 29, 30, 37, 39, 43, 37, 39, 54, 43, 45, 43, 58, 45, 47, 62, 53, 54, 58, 55, 59, 53, 54, 58, 59, 61, 61, 62, 71, 75, 71, 85, 101, 71, 86, 75, 75, 90, 79, 93, 109, 79, 94, 85, 86, 90, 87, 91, 85, 86, 90, 91, 93, 93, 94, 101, 103, 107, 101, 103, 118, 107, 109, 107, 122, 109, 111, 126, 117, 118, 122, 119, 123, 117, 118, 122, 123, 125, 125, 126]
def r2sG : List Nat := [3, 5, 7, 7, 7, 9, 10, 10, 13, 13, 13, 14, 14, 18, 19, 21, 21, 21, 22, 22, 22, 23, 23, 23, 24, 25, 25, 28, 28, 33, 35, 35, 36, 38, 38, 41, 41, 42, 42, 44, 46, 46, 49, 50, 50, 51, 51, 52, 52, 56, 57, 57, 60, 60, 67, 67, 69, 69, 69, 70, 70, 73, 74, 74, 77, 77, 77, 78, 78, 81, 82, 82, 83, 83, 84, 84, 88, 89, 89, 92, 92, 97, 99, 99, 100, 102, 102, 105, 105, 106, 106, 108, 110, 110, 113, 114, 114, 115, 115, 116, 116, 120, 121, 121, 124, 124]
def mpG : Nat := 0x3ffffffffffffffffffffffffff
def pool6G : List Nat := [122524394521347]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 4
  | 6 => 48
  | 7 => 333
  | 8 => 292
  | 9 => 26
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xecb5f7c2c5d8250e93b96cf870dc5fa3
  | 6, 0 => 0xfed3f6a6fc8621c2fa440f16f488f0c1e38e072ade8c8219db2c14f1da1b7dfcd814a819cde2513ac001035dbe74452dbc013819b44e423db2b15729ae42b938adf4fb33a8e1d6849d3d2a0892db60ed907e80cf8fda472e8cf978fa8c79da06894891cc88b911067ea621517b0a09cf789afcba636591d65f93c5ed5a661a3855f1f0d752ae7fab43ceebc2408e80643e0c10933a183cd72c0753bf2273c2721c958fff1782dbc416be269e10a041e70ce97f700a0e8c8509e9377804becb9e
  | 7, 0 => 0x2a95d53728b3129526eefae12650a4c825d2ce66254d36b0249f76b32457c97322bed46021b0ac882192358f216a9568205b4efb1f295e471f21f6831cbdc7791bd7173a1b56186d1aa030a61a1ea21819a372361935201218de981818c6294d17fd77fe17c4581e1776e90c1739f21a13ce7c2713a9910b12705f9c1246b2cf12373fbc122014f9115d2bf210e9dfa1102a1e840f9f0bbe0e150fb00df507b40d1cb5990bfe21200bda75390b5ddb490b4507a70af3449f0a6f002f0a35e04f08eb2c8808c240fe08b20ca80800c97f0657949e064302cb060a6a3f05adbcb6053cbe91052a6eeb04f14f0b04efe59202f6ee5301eaee56014f1671006590fa
  | 7, 1 => 0x63e67dd563d279b560ad96c65feac0205fbd65735dfc1d035cb958a55c8038c55a85d80d59ff99ab59b2f5d3593f69f956b65e435428944e542658d05391adec50145d9c4e60f9c54cbe08404cafc42b4c17da7b4bce8f284ba1a81c4b96cca048dc376746163cbf45c4ca8f4537fad1446036eb438de5084211d02240c821be400d9fb13fdd1e233e4a4b833c7aba583c1464d7390fc9263859d1e03816df6338095fd837bafd7a376dc556373c43c536e9b4de3641265835a6ead7347febe23437b002341521d8335a973e32a63d72321b92e731cb1f3230ceeb8730166e862ef31ebe2e93880f2df7d7e62d64f8e22c44e2fd2c0bc31d2bb7946e2b4d2cc7
  | 7, 2 => 0x920424a691132d5b8ff1716e8fa5c91d8df3f5888bc699bc8bb347378a45b27589c1a697884a06e78839f47e868e905286820878846045eb8406884283d55b4e83b5fb24831cc39282af60f18224bef182052d4580ce88fd7e7d88217e50645d7e264b047e09bf007ddf8e827d6d98b07d65569f7ceb60327b4e07a07959983a795538f8793f96427911f3f078273e6277d0a06477beaefb778c31c877322ee8762482bc75eb62dc7570c6d2747cc2827318b35072d90d4872c5d4397197f39370f2bb846fc74e8e6d1c3e806bfe34726b47c24569fe916369d59c896998238368e44eaa68e379ff67690736673f4c286587c2586546fc1964e7d4c5647e4f74
  | 7, 3 => 0xc639282cc45af3f8c4198dc8c31dbbbfc2dfd697c1e6d52bc1d2ab33c07bc497bfcbdab7be642babbd2f0dafbc586e69bbc58c82b99cdd83b94fde4eb7a1f54db73af671b6e288a1b5f18713b55bb435b40f1e9bb3269d65b18082f6b0eb1d55b096b845b0121dedaff01394afa095e0af5c0aa0af476e04ae1cc239adadd4d7ad89a750aa5c049caa0b4670a999d69aa6c8dad4a67cd53ba5475634a4e76e44a454e127a450281ba2d4b0bba1a089eca13bc272a0d8e4b19f2ea13a9ef5815a9d1992669cc06a8a9c54ffba9b02a3d69a1892b09982f66d993a630598b731ef97b68f5e97acbdb196ce4bb095a3c70c953208b3948c30bf93f5d1c192ac29d2
  | 7, 4 => 0xf300aa8ff2ec0243f2eaf353f2840f3ff19ff405f19545e5ee5d2287ee232b98ed8889f2ed4b5bdbed458c3aec470c6eebfefb4eeb84bb7beabfdbbdea86bbddea3b138ce9930e60e8ba2c45e4d3fea7e4cb9d88e3fe676ce3cd5a8ae36d6b55e2ff0df0e2989782e2279065e15cfaa1e14cbadce123dac1e11730bce02c13c0dc9f5b07dc3e8f5edc31a644dba1a2afdadbb832d94e5bbdd8c02ba6d79a6020d7444a92d63ff00fd61c71efd4a25d6ad1a91410d1817556d17678aed16c9a71d02833bacec118a2cebc9fcbceb9b6ddce0d0bd6cde4a846cd97494dccfe52ceccddd534cc6544b9cbedf5bbca0578e5c926dd4dc8919b2bc7bf2e41c7a5d554
  | 7, 5 => 0xfe0bbef5fda31b0afd5d2f32fa29fc7cf7e7fcb5f7aedcd5f75b0221f6a4da74f5edb246f477ebd1f45160bcf417d57ff33ec79e
  | 8, 0 => 0x35c8138a35758c3a353ad8eb344f0f293415ef4932f7a626321af59831cd2cc231a90883316461b02fa0f73f2e5ad0f42e4d59812dbc729b2d85324f2b76061529d9da5e29bd37e2298a64c92946da27281f543527b71d7424088cbf237cdf752337f35b22a83ace209f677720413c611f598dcd1d29cf891c429a3b1b7a5e6c1b5837d81afe2ed518d249fc18391aa4166637bb13172ba712034bf411aa665d0fccaf800f0eb80d0dcb36fc0d82bce40d3268a60c5d09e50ab4a1890a7b81a90a39349c09d68ccf08f35af20833f081074f616d072f7f9a06d230d8069910f8068a022604d9263804c063540449746d02c61e3b02aad2c500ddf2a300274461
  | 8, 1 => 0x640b0b2163edca6b63c0dad362d2117961fde9e961c4ca0961aab76f61586c75611f4c9560e283725fe8db155faa0f485f8fb3395df314645c09abb45b642e405af5aeb05abc8ed05a85d80d5a0e8d64587cebf457071c3856c51a7055ca6f1f55b569575288adbf51800ebb4f76e66f4f47666b4f3dc68f4f23b3f54ea4dd984c976bcf4c197ce34b8bd0864b68370a4a3e12424999d4f84982a83a488128734858a7fc4719203d46710d2045ec0c41455186bb44d475f444a1f91242a966054127055141063c8740fbaa5140883beb404f1c0b404bf1993d5b38783cecc7523c5a87423c0edef13ac240543a93fdb63a8df7aa38e13390379bce5135d682b2
  | 8, 2 => 0x9fe86e8d9ea809f79e6b37349d5b548d9d4346a799a889eb9980045f988a940b93bd736392e93b1e92e0a5cc925f47ca90bdf7528f7e85b78c564a1f8c32cbff8bf9ac1f8abc432d89b41fc0891d8b73890870db86ca8c49863e8dca84be5e8384833e2e847d64f580f867438059a2527fdacc907ddf8e827d7af2fe7be06ce07b6dd1c67b34b1e67a4dbe1a7a4a86af7a27f81c79eed83c790dfdbf769239d87610422375799391748f851c7433b9e773f5bfea73c806ee723112c2722f1a6070c409cc6ffad12e6e99fac66ccba2d86c78d0ac6c6fb5386c3fb0cc6aad1ab569982383686b79bd67fd978d67f4ec4c67c3833566a00faf6684927765a3f96a
  | 8, 3 => 0xe1daa23be04b7191dfb9ecf3db1f1e4fda3e4308d980a4dad8bf007fd6d9413cd5a17579d3803890d3360f72d303e22ad2cc32a8d18f0176d0deac72cf539ec1caea6e3dc926dd4dc7bf2e41c3cac511c3c94e1ec35c2706c31a71ffc267a10bc07263b9c01f313fbffa6377bf043721beaa9bedbe33af47bab74564ba7e2584ba6412eaba5dd02cb9c254c7b87c35b6b640ec43b5f3d32ab1c03c6db07cfb78afe6373aafb0ccd5ae54042aae13f666ad2b887fac0707d9ac040c56ac03c689aa15d0baa9dcb0daa8f03e1ea850758ba8249728a7d6ccb2a7a34756a77df1eca437d960a4219285a390573ea34f92c2a2dc573ea1227608a0cdf1f59ff6a025
  | 8, 4 => 0xfdcbb131fdae81a5fc481500fbf0e057fbb7c077fb443382fad91c3ef9cf5244f70383bcf6b1a46cf5fca222f4a87c20f4062968f3b5d1abf3481209f2d2750bf2721ab8f1551f9cf11ca230f0fd7c3cf0c94cbff08bbb4af023cf4befbcf3f8ee9ef714ed529dd5eb9a0147ea52f08fe9c11186e98519f3e955a311e8a21715e7484ecae5c202e2e5b9d19ce47ff537
  | 9, 0 => 0xfbb07c3ff4ea3e47ddcd7784cd087d4bcbc2a3a1be137c31b777c4cfb398956eb2f317faac905a35aa179779a31aba40a11191f49222e77085e9baae6aa615615c4f4d0e586cdc5d4d8b8bdc4328eb012a92cbe4227957f712462f1e120d0f3e11f2fca40c51f0e9
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0c0c0f0f0f0f0f000c000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffff00000000ffffffff00000000fff00000fff00000fff00000fff00000f0f0f0f0f0f0f0f0f000f000f000f000ccccccccccccccccccccccccccccccccaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
  | 0, 1 => 0xff00aa00ff00aa00ff00aa00ff00aa00f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0aaaa0000aaaa0000aaaa0000aaaa0000ffffffffffffffff0000000000000000ffffffffffffffffff00ff00ff00ff00ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8ffff0000ffff0000ffff0000ffff0000
  | 0, 2 => 0x333f333f333f333f333f333f333f333ff0f00000f0f00000f0f00000f0f00000cccc8888cccc8888cccc8888cccc8888a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0fff0fff0fff0fff0fff0fff0fff0fff055555555555555555555555555555555ffffffffffffccccffffffffff00cc00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 0, 3 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ffff0000ffff0000ff000000ff000000cccccccccccccccccccccc00cccccc00a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5000000000000000000ff00ff00ff00ff33333333333333333333333333333333ffff8888ffff8888ffff8888ffff8888e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
  | 0, 4 => 0xee00ee00ee00ee00ee00ee00ee00ee0088888888888888888888888888888888fc00fc00fc00fc00fc00fc00fc00fc00ececececececececececececececececfcfcfcfcfcfcfcfcfc00fc00fc00fc00ffffccccffffccccff00cc00ff00cc00cccc0000cccc0000cccc0000cccc0000fcfc0000fcfc0000fcfc0000fcfc0000
  | 0, 5 => 0xc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3e0e0a0a0e0e0a0a0e0e0a0a0e0e0a0a03c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3cf0f00f0ff0f00f0ff0f00f0ff0f00f0fffff0000ffff0000ffcc0000ffcc0000cccccccccccccccccc00cc00cc00cc000000ffff0000ffff0000ffff0000ffffcccc3333cccc3333cccc3333cccc3333
  | 0, 6 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0feeee0000eeee0000eeee0000eeee0000000f000f000f000f000f000f000f000ffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc9999999999999999999999999999999966666666666666666666666666666666ee00aa00ee00aa00ee00aa00ee00aa005a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a
  | 0, 7 => 0x44444444444444444444444444444444ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8ffffffffffffffffff0fff0fff0fff0fffffffff0f0f0f0fffffffff0f0f0f0f00ff00ff00ff00ff00ff00ff00ff00ffeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaaaaa5555aaaa5555aaaa5555aaaa55550f0f0f0f0f0f0f0f0fff0fff0fff0fff
  | 0, 8 => 0xeeeeeeeeeeeeeeeeee00ee00ee00ee00f0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f555505550555055505550555055505550fffffffffffffffffff0fff0fff0fff011115555111155551111555511115555ffffffffffffffff0f0f00000f0f0000ffffaaaaffffaaaaffffaaaaffffaaaadddddddddddddddddddddddddddddddd
  | 0, 9 => 0xfff0ff00fff0ff00fff0ff00fff0ff00000000000000000000f000f000f000f0bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb22222222222222222222222222222222ffffffff0a0a0a0affffffff0a0a0a0affa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffffccccffffccccffffccccffffcccceeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa
  | 0, 10 => 0xdddd5555dddd5555dddd5555dddd5555afafaaaaafafaaaaafafaaaaafafaaaaffffffffffffffff0f0f0f0f0f0f0f0fff008800ff008800ff008800ff008800fffff0f0fffff0f0ff00f000ff00f000ff00cc00ff00cc00ff00cc00ff00cc00cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
  | 0, 11 => 0xffffffff11111111ffffffff1111111111111111111111111111111111111111ffffffffffffffffffffff00ffffff00ffff5555ffff5555ffff5555ffff555555550000555500005555000055550000ffffffff0c0c0c0cffffffff0c0c0c0c0000777700007777000077770000777705050505050505050505050505050505
  | 0, 12 => 0x5555000055550000555500005555f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f330303030303030303030303030303030f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0ffffffffffffffff11111111111111111f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1fff33ff33ff33ff33ff33ff33ff33ff33ccccccc0ccccccc0ccccccc0ccccccc0
  | 0, 13 => 0xfcfc0000fcfc0000fcfc0000fcfcffffffffffffffff0c0c0c0c0c0c0c0cf1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f103030303030303030303030303030303eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffffffffffffffffffff0f0f0f0ffffff0f0fffff0f0fffff0f0fffff0f0aaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa0
  | 0, 14 => 0xffffffffffff0000ffffffffff00000000fc00fc00fc00fc00fc00fc00fc00fcffffffffffffffffffccffccffccffccfafafafafafafafafa00fa00fa00fa00ffffffffffffffff000f000f000f000f00003333000033330000333300003333aaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa0ffff1111ffff1111ffff1111ffff1111
  | 0, 15 => 0xff11ff11ff11ff11ff11ff11ff11ff11f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ffff3333ffff3333ffff3333ffff333333330000333300003333000033330000ffffffff03030303ffffffff03030303aaaa8888aaaa8888aaaa8888aaaa88880f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5fffffffff000f000fffffffff000f000f
  | 1, 0 => 0x333322223333222233332222333322220000fff00000fff00000fff00000fff03f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3fffffffffffffffff0a0a0a0a0a0a0a0a00000f0f00000f0f00000f0f00000f0fffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc000ff00aa00ff00aa00ff00aa00ff00aaff00ff55ff00ff55ff00ff55ff00ff55
  | 1, 1 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0accccc8c8ccccc8c8ccccc8c8ccccc8c8fafafafafafafafafafafafafafafafaffffffffccccccccffffffffcc00cc00ffffffff0f0f0000ffffffff0f0f000077777777777777777777777777777777ffff0303ffff0303ffff0303ffff0303ffffffffffffffff0505050505050505
  | 1, 2 => 0x33337777333377773333777733337777aaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8ffff0a0affff0a0affff0a0affff0a0af0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0aaafaaafaaafaaafaaafaaafaaafaaafffffaaaaffffaaaaff00aa00ff00aa00aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8afafafafafafafafafafafafafafafaf
  | 1, 3 => 0x5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5fffffffff00005555ffffffff00005555ccccddddccccddddccccddddccccddddffff000fffff000fffff000fffff000f0000eeee0000eeee0000eeee0000eeeeffff0f0fffff0f0fffff0f0fffff0f0f0f0f00000f0f00000f0f00000f0f0000cccccc88cccccc88cccccc88cccccc88
  | 1, 4 => 0xffffffffffffffff0000555500005555ffffffff00000f0fffffffff00000f0fffffffffffffffff00000f0f00000f0ffafaaaaafafaaaaafafaaaaafafaaaaaff00ff33ff00ff33ff00ff33ff00ff330e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0effff8080ffff8080ffff8080ffff8080ffffffff05050505ffffffff05050505
  | 1, 5 => 0xccccccccccccccccccc0ccc0ccc0ccc0eeeecccceeeecccceeeecccceeeeccccffff0000ffff0000fff00000fff00000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8ffffffffffffffffffaaffaaffaaffaaaaaaaaaaaaaaaaaaaa00aa00aa00aa00f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f550505050505050505050505050505050
  | 1, 6 => 0xffffffffffffffff0303030303030303f5f50000f5f50000f5f50000f5f50000ababababababababababababababababffffa0a0ffffa0a0ffffa0a0ffffa0a000ee00ee00ee00ee00ee00ee00ee00ee555f555f555f555f555f555f555f555f00ff00cc00ff00cc00ff00cc00ff00cc54545454545454545454545454545454
  | 1, 7 => 0xccccc0c0ccccc0c0ccccc0c0ccccc0c057575757575757575757575757575757ff03ff03ff03ff03ff03ff03ff03ff030f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0affffffffffffffff0000333300003333f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8cccfcccfcccfcccfcccfcccfcccfcccf33303330333033303330333033303330
  | 1, 8 => 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00ffffffaaffffffaaffffffaaffffffaaf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ff0fff0fff0fff0fff0fff0fff0fff0fffaaffaaffaaffaaffaaffaaffaaffaaffffffccffffffccffffffccffffffcc0000aaaa0000aaaa0000aaaa0000aaaafffcfffcfffcfffcfffcfffcfffcfffc
  | 1, 9 => 0xff88ff88ff88ff88ff88ff88ff88ff880000f0f00000f0f00000f0f00000f0f0fefefefefefefefefefefefefefefefecc88cc88cc88cc88cc88cc88cc88cc88f0f0f000f0f0f000f0f0f000f0f0f000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ffeeffeeffeeffeeffeeffeeffeeffeefcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
  | 1, 10 => 0x550055005500550055005500550055cccccc00cccccc00cccccc00cccccc00ff55ff55ff55ff55ff55ff55ff55ff5500330033003300330033003300330033fcfcccccfcfcccccfcfcccccfcfcccccfffffcfcfffffcfcfffffcfcfffffcfcffffff00ffffff00ffffff00ffffff00000000ff000000ff000000ff000000ff
  | 1, 11 => 0xffccff00ffccff00ffccff00ffccff0080808080808080808080808080808080ffffc0c0ffffc0c0ffffc0c0ffffc0c0fffffafafffffafafffffafafffffafafafaf0f0fafaf0f0fafaf0f0fafaf0f0aa88aa88aa88aa88aa88aa88aa88aa880000cccc0000cccc0000cccc0000ccccffccffccffccffccffccffccffccffcc
  | 1, 12 => 0xfffafffafffafffafffafffafffafffaffaaff00ffaaff00ffaaff00ffaaff00ffffeeeeffffeeeeffffeeeeffffeeeef0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0fffffff0fffffff0fffffff0fffffff0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x408020a00504080b0a0950807060105504030201005
  | 6, 0, 0 => 0x408251f090c604190710240c6040813230105604072210210560407201f090c604071e101d056040807011c0c60408100a051b604081302051a604190718010c604080b1005176041303020105604071615140c604081302011261108071001056040f0e010d0c6
  | 6, 0, 1 => 0x408072f050c604080718150c60408070a090c60408072e150c6040807052d0c604030b100a05604072c01050c6040813020a05604080b100a126042b07102a056040810020a056041302010529604071028050c604070e150d0c604082718260c604080b100a006
  | 6, 0, 2 => 0x4071001390c60408130105386040b100a0529604080b0a0537604073618260c604030b1001006040813020100604080b0a05146040802010535604080b340a05604080710330c604080710320c60408312e010c60408130b0109604080701300c6040f1601140c6
  | 7, 0, 0 => 0x4080b07101505704410f10010d0c70407101505290c70407360105370c70419071001120c70408250105370c704080710403f0c7040807103e050c704083d0710010573c080b0701053773c07010537290c70408070e01120c70408071505370c73c081001053b0c70408071801260c70408073a01140c7
  | 7, 0, 1 => 0x407341f05290c704084a0b10010570449071048010c70408131001051b7040b0710051a297040807104701057040105373b290c7040b071036010570408074601050c70425100105290c70408071001450c70408440702010570408071001430c704080701053742704080b07051a3770407051a37290c7
  | 7, 0, 2 => 0x408520105370c704080e01053b0c70408070100370c70441080718010c70408075105500c7044107010d370c704190710051a0c70408102701120c704080b0718010570407180105290c70408070e051a0c704084f0b10010570408071001054e7040807104d4c0c704080b07341f0574b08070105370c7
  | 7, 0, 3 => 0x5a08070105370c704080b0710480170407100105590c70408070109370c70408071001121b70408070114580c70408071057010c70408070156370c70408074801370c70408070112553770452100105290c70419541001050c70407100100290c704410b0710010d704080753100105704191001053b0c7
  | 7, 0, 4 => 0x40807051a553770408076605650c70408076401050c70408071001056370408070105620c7040807100a000c70408610b10051a70408071060050c73c08070105553775f08071001050c704080710265e0c7045d071e100105704080b0710010970407100109290c7045c0710015b0c704081027051a0c7
  | 7, 0, 5 => 0x419071001140c70420251001050c70408130b02010570408071024260c70408071f056c0c704080f1001120c704080710051a1b70408010555373b70407106b36260c76a3c0807100105704690b0716010570449521021050c70408071001680c70407101615050c70403070105140c7040710010d670c7
  | 7, 0, 6 => 0x403070105370c70408077410010570408071001057370407102105720c70004080b100a05604080b0710017170470071001050c704080f10051a0c70408130b1001007040734201f050c704080b10010535704071001056f0c7040810121a3b0c70408071001056e70408076b18260c70408076d01050c7
  | 7, 0, 7 => 0x47d0710057c0c77b08071001050c7040807100a120c70407201001090c704080f0e01050c7040834251f050c73c080b0710010573c07100105290c70408071015050c704410710017a0c70408070105790c77808071001050c777080b0710010570408100105760c704087507102a0570408072e01050c7
  | 7, 0, 8 => 0x408071048150c70408100105810c7040813100201057041907106b010c70408801001050c7040807482e010c74b08071001050c70408071801050c704087f1001050c7040b0701053729704410710150d0c7040307100a050c704080b10010a0570407361801050c70449071021120c70408077e01050c7
  | 7, 0, 9 => 0x408071005870c70408071001125570407100105860c70408073405850c70408251001090c70408130b100112704190b07100105704080701053784704080b070e0105704070e0105290c7040807011f090c70408071001053870407160105830c70408820b100105704080f1001140c70419070105370c7
  | 7, 0, 10 => 0x40807108e050c70407201001120c70408078d141a0c75a08071001050c70408071002011278c080b0710010578b08070105370c70413030b10010570441071601140c7040807341f090c70408071001090c7040807106b8a0c70489071001050c7042b0b07100105704491021053b0c7040807100105887
  | 7, 0, 11 => 0x495070105370c70408070105371b70408106b263b0c70408100105553b70408079401050c704080710051a5570408130701090c70408130b10051a70410270105290c70408071001930c704080792100105704088d01143b0c73c08071001055570408071001910c70408270105370c704080701908f0c7
  | 7, 0, 12 => 0x4080112373b0c70407103601120c7040807241f050c70408251001120c70408104831010c704201001053b0c7040807121a370c70408071005970c70408071015120c70408071001960c704071001051b29704072010051a0c70407103605260c70408071002051a73c08070112370c7040701055537297
  | 7, 0, 13 => 0x4082510051a0c73c080105373b0c7040f100105290c7049c071001050c70408071801120c73c0807051a370c7040807340a050c704071001059b0c7049a070105990c704080f0105370c7041001123b290c7041907106b260c7040807341f120c70408071098050c704080b0710121a7040710121a290c7
  | 7, 0, 14 => 0x408078d019f0c704071015050d0c70403071001000c70410051a3b290c70408106b27260c704103601053b0c70408070a05140c704080b07101d0570408521001120c79e08071001050c70408071048260c70408051a373b0c7040807109d050c704071036051a0c704081015053b0c704083d070105377
  | 7, 0, 15 => 0x469071601120c7044110010d3b0c70408a31001050c704085210051a0c70408070105a20c704080710001a0c704a1071001050c7044107100d1a0c70419071015050c70408070e15050c704081801053b0c70408130b3401057040807231001057a008071001050c704080718051a0c70408341f053b0c7
  | 7, 1, 0 => 0x449072105370c70408071001058470408ab071001aa7040807a901a80c7040807100105a7704081048013b0c704080710091a0c7a608071001050c7000408130201056040807100105a570408070a05370c704080710481a0c70419071001050c70408130b01051470408070e01050c7040807a401140c7
  | 7, 1, 1 => 0x4691601053b0c70408071001b00c7040825101f050c704080b0710af05704410710ae010c704ad0b07100105704690716051a0c7040f101601050c70410362701050c704071021057a0c704490b0710210570441070e010d0c70407100a05290c704080701ac140c704081001093b0c70408071015140c7
  | 7, 1, 2 => 0x407100105552970495071001050c704130b1001052970403071001120c70408076b26370c70408071001b50c704b4071601050c70408100105b30c70408130b01053770408071001b20c70408100105b10c704080b078d011470408271801050c704078d0114290c70408610b10010576a3c08070105377
  | 7, 1, 3 => 0x40710020105297040807100105bb7040807ba01140c704080f1015050c704080710b9050c70449071015050c70407200105370c70408071005170c70408071005b80c7040807100105b770408070201053770407b61001120c70408070105376e73c08071001120c704080b07106b2670407106b26290c7
  | 7, 1, 4 => 0x3c080710051a0c7040b07100112297040807106b150c70408130b100a05704080b0701123770407011237290c704030710051a0c70408072210010570419071021050c70408071001be0c7040b072010010570408bd1001050c70408070105bc0c7
  | 8, 0, 0 => 0x408071001121a0c8040807101801050c8044108071001120c80408610710051a0c804080710014d050c800040810051a3b0c704080b07100105128040710010512290c80408100105263b0c80408071001bf050c80408078d0105370c804080734101f050c8040807100105720c80408071005261a0c8040807010512370c80408100105373b0c8
  | 8, 0, 1 => 0x408c4071001050c8044908071001120c804c307100105290c8041907100105260c80408071001059f0c80408c3070105370c804c208071001050c80408106b01053b0c8040807100105850c8040710010529c10c8040807106b051a0c8040807100190050c804080710ae01050c80408c0071001050c804080b078d100105804078d100105290c8
  | 8, 0, 2 => 0x40807100114260c8040807103a01050c8040807100105000c8046907101601050c80441071001050d0c8000449071021050c70408ab0b07100105800040807100a050c7047d080710051a0c804080710c501050c804081001051a3b0c8040813071001000c80441081001053b0c8040807100105350c8040807ba1001050c80441080710051a0c8
  | 8, 0, 3 => 0x408106b2701050c8040807100105c70c8040807100105090c804080b07341001058040734100105290c8000408078d01140c7040807100112290c80408071001058f0c8040807104801050c80449081001053b0c8044108070e01050c8040807340105370c80408071001123f0c8040807a91001120c80449080710051a0c804c608071001050c8
  | 8, 0, 4 => 0x44907100121050c80408071001054c0c8040807510105370c804080b07100105148040710010514290c804080710051a7c0c804080710ca01050c804080710010a050c800040807106b260c7000408071001055570408c9071001050c8040807010514370c8000408130b100105704080710011f120c8040807100105830c8040807c81001050c8
  | 8, 0, 5 => 0x40710010529ce0c8040807cd1001050c804080701050d370c8040807101f051a0c8040882071001050c8040807104001050c8000408070112370c704081001053b290c80408750b071001058040807010537500c80408071001cc050c8000407201001050c704080710cb01050c80004080710020105704080710051a290c8044108071001140c8
  | 8, 0, 6 => 0x4080b07100105378040710010537290c8000408071015050c704080b071001051b804080b07100121058040807104d051a0c8003c08070105370c7040807106b01260c8041303071001050c8040807012105370c804080b071001050d80004080b071001127040810011f053b0c8000407100112290c7040813071001120c8040807100105580c8
  | 8, 0, 7 => 0x40807341f050c70408cf071001050c80441080f1001050c8044941071001050c80004080b0710051a700040710051a290c70408130710051a0c804080b07100105268040710010526290c8040807100105c10c80004080105373b0c7040807101601120c8000407103601050c70408071001056c0c800040807051a370c7040807010526370c8
  | 8, 0, 8 => 0x4410710010d0c70408d5071001050c804410807106b010c8040807100105d40c804080b07106b01058040807d31001050c80407106b0105290c804d208071001050c8000408071801050c7049a08070105370c8040807100e01050c8040734201001050c804d108071001120c8040807100105d00c80408076b0105370c800041001053b290c7
  | 8, 0, 9 => 0x4080b071001051a804071001051a290c8000408071048010c704d1080710051a0c80441080b071001058044107100105290c80408440b0710010580408071001d6050c80408101601053b0c804080701051a370c8045c08071001050c8044108070105370c8040807100115050c8040807010537990c80408071016051a0c8000408071001000c7
  | 8, 0, 10 => 0x44907100105290c8046908071001120c8040807011f05140c804dc08071001050c8000469071601050c7040807104001120c8044908070105370c804080710010555378040807db1001050c8040807100105da0c8040710010529d90c80408d8071001120c8040834251001050c8000408071001090c704080734011f050c8040807100105d70c8
  | 8, 0, 11 => 0x40807341001090c8040807100105500c8040807100105ce0c8040807010537290c80469080710051a0c8040807100105a80c80408078d1001120c8040807105101050c8040813073401050c8040807100105de0c80408d80710051a0c804dd08071001050c804080710051a4c0c8040807100105670c80408071001057a0c80449080b071001058
  | 8, 0, 12 => 0x4080b0710011f058040710011f05290c804080b0710012a05804b408071001050c80408071005121a0c80408c3071001120c8000403071001050c7044107101601050c8045d080b071001058040807011f05370c8040807661001050c804080b0710010529804e008071001050c80469081001053b0c80408df071001050c8040813070105140c8
  | 8, 0, 13 => 0x40813070105370c80408c30710051a0c80407106b3601050c8040861071001050c804080b07100201058040807019005370c8045c08071001120c8040807160105140c804088d1001053b0c80408071001055e0c8003c08071001050c7040807100105650c80408d5071001120c80408078d10051a0c8041908071001050c80408100105123b0c8
  | 8, 0, 14 => 0x40807160105370c8000419071001050c7000408070e01050c70408076b1801050c80408c4070105370c804e308071001050c8040807341001120c8044108071015050c800040b07100105297041307100105290c8049a08071001050c804080710e201050c8040807100105e10c8040807102401050c80004080b070105377000407010537290c7
  | 8, 0, 15 => 0x408071005141a0c804080710010d120c8040807102105260c80408e4071001050c80408070105378f0c80408341001053b0c804d107100105290c8040807100112a80c80408073410051a0c8047d08071001050c80408078d1001140c804d108070105370c8040807100105d90c804081307100a050c804080b07101601058040807100114120c8
  | 8, 1, 0 => 0x4080710121a0c7040807a91001050c8040807100126120c804080b071e100105804084f071001050c8044908521001050c80408d8070105370c80408078d0105140c8040807100112370c804084a071001050c80408e5071001050c8000408071001051b7040807100121120c804080b07100105aa80408100105143b0c800040807010555377
  | 8, 1, 1 => 0x46907100105290c8040807106b01120c80408071001ac050c80408071021051a0c83c0807100105370c804081001050d3b0c8046908070105370c80004081001123b0c70408071001058a0c8040807106b05260c80408076610051a0c804080710050d1a0c80408071001125b0c804d807100105290c80408071001053f0c8040807a41001050c8
  | 8, 1, 2 => 0x4080710051a650c80408100121053b0c804080710051a370c80469080b071001058
  | 9, 0, 0 => 0x40807100121050c80408071001050d0c8000408071001120c7040807100105140c8040807341001050c80408c3071001050c80408078d1001050c8040807100105120c8046908071001050c80408d8071001050c804d108071001050c8040807101601050c80004080b071001057000407100105290c7040813071001050c8000408070105370c7
  | 9, 0, 1 => 0x4080710011f050c8040807100105290c8044908071001050c80408071001051a0c8044108071001050c8040807106b01050c80004081001053b0c70004080710051a0c7040807100105260c8040807100105370c8
  | 10, 0, 0 => 0x408071001050c7
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 68
  | 9 => 68
  | 10 => 60
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf94fe27ca7f82f94fe27c93ff979af977cd7f1f79af977cff9f1e7396efb9cbdbf7396efbb8f3dfffffffe0004043fffffe049040afff9107ffca48fff9107fffca039af977cd7f1f7803901cb69f149dedbb4ef67e79dedbb4ff1e7f5ce5bbee72f6fdce5bbeee3cf7f
  | 0, 1 => 0xf94fe27ca7f82f94fe27c93ff979af977cd7f1f79af977cff9f1e73900039c88087390003b8f0803ffffffffffffc0000000920010ffffffffffffff94fe27edbffd677b6ed3bd9f9e77b6ed3fc79fd7396efb9cbdbf7396efbb8f3dffffe441fff2923ffe441ffff280
  | 0, 2 => 0x621244b109818621244b00e180b9ae041cd721239ae041cff92009dedbb4ef67e79dedbb4ff1e7f58a5936c52f0f58a5936ce38f1effffffffffffffffffffffffffe31a44118d090231a44111c3080fffffffffffffffffffffffffff9af977cd7f1f79af977cff9f1e
  | 0, 3 => 0x84ac19425646584ac1943f06473ffe441fff2923e52401fb6f2809dedbb4ef67e79dedb24ff1e7d5ab5d36d5af8f5ab5d36de3af9e000000000000006b01d81240029884912c426061884912c038602fffdbb7ffefeffffdbb7fffeff79af977cd7f1f79af977cff9f1e
  | 0, 4 => 0xf94fe27ca7f82f94fe27c93ff944612ac230969c4612ac2e0497df94fe27ca7f82f94fe27c93ff97ffffffffffffffffffffffffffffffffffffffff94fe27edbffd7fff6edfffbfbfe53689fb6fbf59de9104ef42409de9104ff1c203ffe441fff2923ffe441ffff280
  | 0, 5 => 0x84ac19425646584ac1943f064739af977cd7f1f79af977cff9f1e7b53e6bda9b9a7b53e6bc0f9b8f9ae2c9cd7272b9ae2c9cff9261fff9107ffca48fde9107ffbca0277b6ed3bd9f9e6536893b479f50006ef80035b70006ef800035fe77ad533bd494277ad533fc7482
  | 0, 6 => 0x1941a20ca03821941a20c018387ffe441fff2923ffe441ffff280000000000000000000000000003ffffffffffffffffffffffffff1184ab08c25a71184ab0b8125f7b9ed53dcf6963b9ed53d1fb682f94fe27ca7f82f94fe27c93ff9654a2c92a5070a54a2c921c5061
  | 0, 7 => 0x8c691046342408c69104470c20277b6ed3bd9f9e77b6ed3fc79fdffffffffffffff94fe27edbffd7fffffe3284e4bfffffe34964eb06b01d835807d06b01d836c006bdefbffef7f7ffdefbffeffdf7f73900039c88087390003b8f08006506883280e087fc6fe34960eb
  | 0, 8 => 0xffffffffffffff94fe27edbffd79af977cd7f1f79af977cff9f1e8c691046342408c69104470c203ffffffffffffffffffffffffff000000000000000000000000003ffffffffffffc6504003926090ffffffffffffffffffffffffffe77b6ed3bd9f9e77b6ed3fc79fd
  | 0, 9 => 0xfffff27ffffcafffff27fffff9400000000000001ac076049000a7396efb9cbdbf7396efbb8f3dfd884912c426061884912c038602ffffff8881192ffffff892511afef7fbff7bfeffef7fbffe7fffffffdbb7ffefeffffdbb7fffeff7ffffffffffffffffffffffffff
  | 0, 10 => 0x9de9104ef42409de9104ff1c201ef5fbef7afefdef5fbefe3effffffffffffffff1941a20e4983c7e53689f29be0be53689f24fbe5ffff5dffffe7df94f407edbfe53e53689f29be0be53689f24fbe59dedbb4ef67e79dedbb4ff1e7f46506883280e0865068830060e1
  | 0, 11 => 0xffffff8001010ffffff8124102800000000000000000000000000ffffffffffffffffff27fffffd7ffe441fff2923ffe441ffff2808c691046342408c69104470c203fffffe3284e4bfffffe34964eb00024480010100002448000100821040010808002104001002080
  | 0, 12 => 0x39af977cd7f1f79af977cff9f1e621244b109818621244b00e180b9af977cd7f1f79af977cff9f1efffffffffffff000000024800406506883280e0865068830060e1fb5fe6fdaff9afb5fe6fc9fff9e77b6ed3bd9f9e77b6ed3fc79fd
  | 0, 13 => 0x6ef80035b70006ef800035ffffffffffffffc65068839260f1e6be5df35fc7de6be5df3fe7c7800000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffe3db64fbffff5dffffe7dffff5dfffffe79ce5bbee72f6fdce5bbeee3cf7f
  | 0, 14 => 0xfffffffffda58ffffffffffda281ac0760d601f41ac0760db001affffffffffffffdeffb7ffbfff7defbffef7f7ffc43b89eb6df75fffffffffffff00000002480040000912000404000091200004027396efb9cbdbf7396efbb8f3dffffe441fff2923ffe441ffff280
  | 0, 15 => 0xf94fe27ca7f82f94fe27c93ff979af977cd7f1f79af977cff9f1efffb54fffda58fffb54ffffda09884000c422021884000c038200ffffff8001010ffffff81241029ce52ace72b6bdce52acee3cb7d1941a20ca03821941a20c018387fffffe0004043fffffe049040a
  | 1, 0 => 0x621244b109818621244b00e1808001bbe000d6dc001bbe0000d7f7b53e6bda9b9a7b53e6bc0f9b8fffffffffffffc44028829240710000a200001820000a200000187f7bfedfbdff9ff7bfedffcfffd06b01d835807d06b01d836c006be53f89f29fe0be53f89f24ffe5
  | 1, 1 => 0x1100a208801821100a20801018677b6ed3bd9f9e77b6ed3fc79fdf7befffbdfdfff7befffbff7dffffffff3bddfdfffffff3fd7dffffffff8ca1210ffffff8d25922bb9ed53dcf6963b9ed53d1fb682fff9107ffca48fff9107fffca03ffffffffffffc2104001922090
  | 1, 2 => 0x621244b109818621244b00e1809ce5bbee72f6fdce5bbeee3cf7ffff9b27ffcbcafff9b27fffcb879af977cd7f1f79af977cff9f1e7396efb9cbdbf7396efbb8f3dfffffffffffffffe53f89fb6fff57396efb9cbdbf7396efbb8f3dfdef5fbef7afefdef5fbefe3efff
  | 1, 3 => 0x9d69b24eb43c29d69b24c71c387fffffe0004043fffffe049040a9dedbb4ef67e79dedbb4ff1e7f7ffe441fff2923ffe441ffff2800006ef80035b70006ef800035ffffe6c9fff2f2bffe6c9ffff2e11941000ca02001941000c01820277b6ed3bd9f9e77b6ed3fc79fd
  | 1, 4 => 0xfffffffffffff00000002480043fffffe000464bfffffe049046bfffffffffffff0000a2024801c7defbffef7f7ffdefbffeffdf7ff94fe6fca7f92f94fe6fc93ff9c6506883280e0865068830060e1fffd197ffee6dfffd197fffee73fffffe1084843fffffe149248a
  | 1, 5 => 0x9dedbb4ef67e79dedbb4ff1e7f7fff6edfffbfbffff6edffffbfdfff9107ffca48fff9107fffca0256b2ed2b5979e56b2ed2fc597dffffffffffffffbdfefffdffffdce5bbee72f6fdc41b88ea2cf75eeff5df77fe7deeff5df7fefe7a10a041085010210a04101c1000
  | 1, 6 => 0xfffffffffffff00000002480043bbe441ddf2923bbe441dffb2807396efb9cbdbf7396efbb8f3dfffffd77ffff9f7fffd77fffff9e06b01d835807d06b01d836c006a31a44118d090231a44111c308006b019035806d06b019036c006231a44118d090231a44111c3080
  | 1, 7 => 0x9ded194ef66659ded194ff1e67231a44118d090231a44111c3080f94fe27ca7f82f94fe27c93ff946506883280e0865068830060e1fffffffffffff0002448248104bdefbffef7f7ffdefbffeffdf7f9dedbb4ef67e79dedbb4ff1e7f5884912c426061884912c038602
  | 1, 8 => 0x7396e239cbd8a7396e23b8f3d97ffffffffffffffffffffffffffe6bc19735ec6de6bc1973fe6c73e53f89f29fe0be53f89f24ffe5fbdfeffdeffbffbdfefff9fffffffffedfffffbfffffedffffffd0006ef80035b70006ef800035ffffffffffffffffffffffffffff
  | 1, 9 => 0xf9cfeb7ce7fa7f9cfeb7f93fff4001936000d0d40019360000d1effffffffffffffffffffffffffe6736ad3399e9e6736ad3e479fde6be50735fc48e6be5073fe7c1392b965c95f19792b965cfc9f1cffffffffffffffffffffffffffffffd77ffff9f7fffd77fffff9e
  | 1, 10 => 0x4201002100400420100060000277b6c93bd9f0a77b6c93fc79e5fd6ff27eb7fc2fd6ff27cf3ff9408401204200600840120030002fffdbb7ffefeffffdbb7fffeff7fffffffffffffffffffffffffffffff27ffffcafffff27fffff9400003600000d4000036000001a
  | 1, 11 => 0xfdeff27ef7fc2fdeff27ff3ff9402102401090940210240e0091cfffd197ffee6dfffd197fffee73fffffffffffffffffffffffffff7be5dfbdfc7df7be5dfbff7c79c61bace30f69dc61bacee0cf7d0004ab00025a70004ab000025f7f7bfedfbdff9ff7bfedffcfffd
  | 1, 12 => 0xfffffffffffffffffffffffffffef7f89f7bfe2bef7f89fe7ffe5fffffffffffffffffffffffffff8a7937c53f0f78a7937ce79f1e73964db9cbc3d73964dbb8f3c7bffffffffffffffffffffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf80fe07c07f80f80fe07c007f831838718c18183183871800180031906398c9c9f3190639b8f1cfffffffe0000003fffffe0000000fe00007f00000fe00007ffe00031838718c1f1f30038018001f0001ed9b00f636301ed9b03f1e374c001806007270c001806e3873e
  | 0, 1 => 0xf800607c01c80f800607c001c831800018c070731800018ff871e31900018c80003190001b8f0003ffffffffffffc0000000000000ffffffffffffff80fe07c007f800036600018d800036600fc18dc01800300c1c1f018003038f1c7fffc001ffe0003ffc001fffe000
  | 0, 2 => 0xfff267fff9c9ffff267fc0f9c8f1800018c000031800018ff800001e00300f000301e00303f1807400000000070700000000e3871efe0ffc7f07ffcfe0ffc7ffe7ffb39be719cd8d8339be7191c38c0fffffffffe363fffffffc0063031838718c1f1f31838718ff9f1e
  | 0, 3 => 0xc180006060000c1803f06073ffc001ffe0003e00001f00000001ed9b00f636301ed8003f1e30021860010c7c702186001e3a7de000000000000007f01f83ff807ff84993fc27273f84993f038722fff0037ff8003fff0037fff8074003060001f1f00030600ff9f1e
  | 0, 4 => 0x300de01807f80300de018007f8006000c030000c06000c0e0401dc00f806007f00c00f8060007f0007b66c03dfdfc07b66c0ffffdfc7ef9f63f7f7fc00f8060007f03fff66dfff8d8fe03601f0018c001e00000f000001e00003f180031f80018fc00031f80018ffe000
  | 0, 5 => 0x381c789c0e0e0381c789ff060f000000000070700000000ff871ec7e38763f1f1fc7e387600f9f0f18078f8c00e0f18078f8ff80e1fff0007ff8000f9e0007ff1800007b66c03d8d8c00360000018c0000fff8007fff000fff80007ffc07899203c72700789920fc6722
  | 0, 6 => 0x39f1e39cf838339f1e39c018384c7c00063e0000c7c0006ffe00001f00380f800301f003800180071fbe7d8fdfdff1fbe7d8ffffdfcf820767c0003cf820767810074c1f7e260ffff0c1f7e261fbfe23000601801c8030006018001c83de79ffef3838fde79ffe1c5821
  | 0, 7 => 0x6d980036360006d980070e30006366c0318d8c06366c0fc58ddffffffffffffff9ffe3fc01ff87fffffe73e0e0ffffffe70060e107f01f83f807f07f01f83ff807cc671ee633f3fcc671ee6ffdf3f319f9c18ce360319f9c1b8f6300e7c78e73e0e0cffc7fe7ffe0ff
  | 0, 8 => 0x31fdfb98fffff300de018007f83183e718c1fdf3183e718ff9fdece0f9c6706360ce0f9c64706303ffffffffffffff83ff1fff9ffece0f9c6706360ce0f9c64006303ffffffffffffce7c0007006000fff063fff9c9ffff063ffff9cff3fbe7d9fd8d8f3fbe7d9fc78dd
  | 0, 9 => 0xfe0fe07f07f80fe0fe07ffe7f8000000000000001800700ff801eff9267ffc9c9fff9267ff8f1cfcc041826027270c041826038722ffffff98c8083ffffff98010087e03f81f01fe73e03f81fe39ffefffd9b7ffe363fffd9b7fffe374c7c18e63e727cc7c18e6ffe73f
  | 0, 10 => 0xcfef9c67f6360cfef9c67f1e300e7c18e73e727ce7c18e7e3e73ffffffffffffff39f1e39c018387e00001f000003e00001f000000fffe1c7fffc7cf80e007c007c03e03601f018c03e03601f0018c039fdfb9cfe3e339fdfb9ff1e3f407860c03c0c0c07860c00060c1
  | 0, 11 => 0xffffffe700000ffffffe40000033808119c000033808119000000fffffffffffffffffe07fffff83fffe71fff8d83fffe71ffff8c0ce60006730000ce600064708003fffffe03c0c0ffffffe00060c1000ffc8007ffc000ffc80007f8821860010c0c0021860010020c0
  | 0, 12 => 0xf9c0006360000f9c00006303f879f3fc3f3f3f879f3fff9f3ec602046301c1cc60204600e1c0b1838018c1f0731838018ff9f1efffffffffffffce020464000003ffcf9fffe0e0fffcf9ff0060e1fe1fe4ff0ff9cfe1fe4fc0e7f8807b66003d8d8007b6600fc78dc
  | 0, 13 => 0xf9f0007f7f000f9f00007f7fffffffffffffc07860c00060c1ce0e1c6707c7cce0e1c67fe7c78e041827020200e04182700002031fdfb98fffff31fdfb9bffffffffffffffffffffffffe70060e1fffe1c7fffc7cfffe1c7ffffc78c641806327270c641806e3c73e
  | 0, 14 => 0xfffffffff8000fffffffc0000001f807c0fc01fc1f807c0ffe01fffffffffffffff9effb7ff1fff7de79ffef3f3ffc03981e001f20fffffffffffff01f003800180040009920007270000992000072231906398c9c9f3000601b8e1cfbffc811ffe0003ffc811fffe000
  | 0, 15 => 0xfe0fe47f07f80fe0fe47c007f83003861801f1f30038618ff9f1efff264fff9c9cfff264ffff9c8bf84001fc20003f84001f038000ffffff9c08080ffffff9c000080c6400c632000cc6400c6e3c01d39ffff9cfe3e339ffff9c01e387fffffe03e000ffffffe0006001
  | 1, 0 => 0xfe1060ff09c9cfe1060fc0e1c88003ff0001fff0003ff00001ffefff3e7fff9f9ffff3e7fc0f9f8fffffffffffffcc6418e60040210001e380003830001e380000387e03fe1f01ff83e03fe1ffc1ffc07f00383f801f07f00383ff807fe03ff1f01ff83e03ff1f001fe0
  | 1, 1 => 0x31906398c80833190639801008407b06c03d818c07b06c0fc781df79e7ffbcfcfff79e7ffbff7cfffffffe03d8d8ffffffe00018c0ffffff9cf8000ffffff9c018003f9fff3fcffff3f9fff3f1fbfe2fff060fff8080fff060ffff8083ffffffffffffc21860010020c0
  | 1, 2 => 0xfe1ffcff0fffcfe1ffcfc0e7f88c6400c632707cc6400c6e3c71ffff063fff8083fff063ffff80871830618c1f1f31830618ff9f1e31f06398f9c9f31f0639b8f9cffffc18fffe727fe00181f00072031806318c1c9f3180631b8f1cfce7c78e73e7e7ce7c78e7e3e7ff
  | 1, 3 => 0xfffffffffe3e3fffffffc71e387fffffe0018d83fffffe00018c001ef9f00f636301ef9f03f1e377ffc00fffe000fffc00ffffe001000dfb8007fff000dfb80007fffffc78fffe0e0fffc78ffffe0e139f0001cf800039f0001c01800007b60c03d8c0c07b60c0fc78dd
  | 1, 4 => 0xfffffffffffff000f9c00006303fffffe0000e0ffffffe00000e1fffffffffffff0001e380000387de418fef2727fde418feffc73ff80fe4fc07f9cf80fe4fc007f88c7c78e63e0e0cc7c78e60060e1fff0007ff8000fff0007fff8073fffffe10c0c03fffffe10020c0
  | 1, 5 => 0x1ed9b00f6363000d9803f06370c7f66c63f8d8cc7f66c6fff8ddfff0007ff8000fe00007ffe000006306c031818c06306c0fc581dffffffffffffff99fe3ff8f7ffcc6418e632727cc001806000720ce6f9c6737f7cce6f9c67feff7b1838718c1818318387181c1800
  | 1, 6 => 0xfffffffffffff3810609c0000833980019cc00033980019ffa0003990639cc9c9f3990639f8f1cffffc001ffe7073ffc001fffe71e01f01b80f807f01f01b83ff807f3ffe7f9ff8d8f3ffe7f91c78c107f01b03f806307f01b03ff807719be718cd8d8319be7181c38c0
  | 1, 7 => 0x1ec1800f606001ec1803f1e073f9fff3fcf8f83f9fff3f1c38e0f81fe0fc0ff80f81fe0fc007f80e7c18e73e020ce7c18e7006021fffffffffffff00026480001c8b1e387d8f1f1ff1e387d8ffdf1f01fd9b80fe36301fd9b83f1e377f80991fc07273f80991f038722
  | 1, 8 => 0x31906018c9c803190601b8f1c83ffff8fffffe7fffff8ffffffffc60c186306060c60c1863fe6073e7ff8ff3ffe0fe7ff8ff007fe1f99fe3fccff9ff99fe3ff8f7fffffffedfffff8fffffedffffffd0000638001c9f00006380001cffffbffdffdffffffbffdfffffff
  | 1, 9 => 0xf98fe37cc7f83f98fe37f817ff4003870001f1f00038700001f1ef7fffffbffffff7fffffbfffffc06360c0318c0c06360c0e058ddc60e006307c00c60e0063fe7c03003861801f1830038618fc1f1cf9fffbfcffffff9fffbffffffff1fb8718fdf1f31fb8718ffff1e
  | 1, 10 => 0x6601c033006006601c0070800007b60003d8c0007b6000fc78c0fe6ffc7f37fe0fe6ffc7c70ff801840120c200701840120038002c7ed9b63f6363c7ed9b63ffe377fffe7dffffdfffffe7dfffffdfffffe07ffff80ffffe07fffff8000007e00001fc00007e000001f
  | 1, 11 => 0xf9efe07cf7f80f9efe07ff1ff8000000000000000000000e0001cfffc187ffe060fffc187fffe073fff9ffffff3fffff9fffffff3ff79e1c7bcfc7cf79e1c7bff7c78c6018c630720cc6018c6e0473d000d9b0006363000d9b00006377e7bfedf3dff8fe7bfedffc7ffd
  | 1, 12 => 0xff9fffffcffffff9fffffff7fffe67f81f33fe03e67f81fe3dfe0fffdfbffffffffffdfbffffffff003801801f0730038018e39f1e31900018c9c1c3190001b8f1c7bfffff1ffffff3fffff1ffffffe
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 106 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 106 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 230 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 230 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 230 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 230 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 2
  | 6 => 28
  | 7 => 471
  | 8 => 508
  | 9 => 35
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfabc048b23599079
  | 6, 0 => 0xfe1b107ff092a5bce93221bad690940ed120adf0c5c3633dc34ea0edbc7ee91db6367aa1a4c6aa6a9f0b8c1599bb5dc69109b2ef6f168dc9686c27015ab6fbef4c17da7b4652309a3d83c0b43a5ce28233cb2d2025c3791218f5630d11cfada810a213f9060f554b04e8b58c03b29c1b
  | 7, 0 => 0x22b6e41b22776461225eb2ef2236d47221cb556f20946edb2022f7f51fadc5b81f3b29621ed7b4ba1ed5b76d1cbc460c1c546f011c1b4f211b02b21519dea58d195bc1fb190ee44f19011df918a9740017b08970175861371720c066166030cc165ad6cc15ff762c152fb4ee14094de512c994d312462f1e120d0f3e11b81b0611b1fe8610ffcc9c10fcc8a6101631ce0f1efc4f0e4e2f900d261ffd0d1d99450ca42c5e0c51f0e90c50b1400c4eb3f30c3741000bd197cd0b7efc6a0b04905b0a69e8c109d1cbb009a77f170977b66d09380fd408ec6783076b803c06702c4b05bbb0bd0587632c0549720604f6639b037872b202a8b174017b4a0500d441bd
  | 7, 1 => 0x4c30b8a94b5ae9c44abd17144a4e736549da3a1a49432ed848404e5647690df247541653472b46ac45ec0c41440b69fa40f555e23fd12bfb3f0ca2f23ea76fab3e37de0c3e2400eb3e19e1073e02b9c43dab0aa53da1925e3c3901413c0edef13bdd40a63b8824803a1dec7b39db9451383f350d375336a03675ac15349c32e33462ce263374073f333443b732a75c7932836293328181fc3256cf7d311bb38730e893b3304c1ebc2f89bf642f2ce4cc2edb727b2ea2529b2cc663a72c6d3bcb2c5edd722b8c9e672b3f02d92b30777a29cea10f28e7344628a63d6f2879f2b52763609f25de164a244f18fe23daaaca239816802383cc20237cdf75231151c2
  | 7, 2 => 0x7093c980708c04e06eb8d1a76e7d7d3d6e1219f96de910696d80e6b96bcb32f56ba5a53a6b9213156a61d7f4695fc0e76880bd9d686eb7e96806ec1e662799f565e238a965d6f4c06524d4b464e4a61b64b7501c64b509b764b2fce363e0daa3624058c761c56d4a6145a553613ae8b16128c27a609f99ef5f8fb3395f722f0b5e542e935e0501665cd85bc05bcfa0de5acaf7bb5aa9b1995a25d20558d6503158aed3c858632b77571c0e9656fee7b256e2443056c51a7056090c655608a6c756089bd155e5f96d55cf86e75490727554891888531b31dc52a82ea9520526955143c95d5042b19a50146892500991ba4f4bf2ac4efcab694ebea1d94cc298d0
  | 7, 3 => 0x8c5bedf68c2d62ba8acb3b1d89fac67789c5d39089a4f14a8896c6c18812eded87e640478794cdf6875bae168750769e873708008615281085ec7009858d57f8855611828415ca21840328a083e9d2f583abaf398323c835823ec0d781f845f0805f57a7803527297fb9bcc77f7fd01e7f0541c27e52366f7e19168f7d4c2e8a7d4a313d7cfd474b7c64cf447c3d279b7be3ffbf7b92d5907b6057077a4dbe1a786f4539785df83a784437a37802883377911035778f12e87713c9a176da249376ba1dcf7654765275fc96b075d861e675a260a674ad0fdc7480cfe87473effc7465084273dd4e9e73bf77c173a42ebe722f1a6071f93285715367b170f82e5c
  | 7, 4 => 0xac9d4b7eac90168bac42de03ab52d8f7aa446650a852ecffa84eb3eaa81cbdcfa7a34756a7189af8a6b5c5a1a68b9523a658f42ca616b6f5a610798ba5fa450da5b70c88a55cbd61a4ac97d0a46f8489a30dd09ba2939595a23a6db9a20951b7a1e8076da18251f9a11191f49ebe1e089eb466349e36c5729dede79d9d65f69e9d30928d9c542b6c9bfa3b6f9b14c1819ab3a5e79a9532f49a33db089a091311996fd4f098825a89986b60209805368397332a1496a20aa0961fefa2960465df95b8ea39949cb6d393b6f3a19240c04191e8810f9113a2ba8faee49f8f66a2968edc28b08e8366e68e40b9f28e112fb38da15e9c8d4fec4b8d1856528cd964bb
  | 7, 5 => 0xcb214f4fcab28e00c9c08c47c987c7c4c945605bc9226f31c8ec387fc7699c7ac671ebdfc5c6048cc56630fac506b13dc3f793dcc3e25d53c2931cfdc1ef4465c18604b2c0ea592ec0dd8786c08a4902c047c27ec038cd43c0219fb6bff642c5bfba1f23bf2e94b3beb6a4dfbe8e421abda6d551bcf8789abc6d39bbbc2492beba3d9ccfb9ff00ceb89a4bd5b777c4cfb720f2d4b710088cb69361a9b678c9cab6595b28b594d415b57f9fa7b4e29900b4d9d4e0b439806cb398956eb36ec44cb2df2d80b2dc8055b2998481b218955db1e8ccb3b17be717b15d7dc9b0616476af76caacaf489187af16551daec08c48ae893182ae54042aadd406afadc0bf04
  | 7, 6 => 0xf1927c23f0febeaaf0ee59f1f0e783b6f0b53a11f0af8180f05a6807ed47d3f3ed33df06ec951fcaeafa1bbcea9f905bea4e01d6e9c6fc6ce93fb4ede9094971e80056d4e7dad2e7e7a6c6a4e73c13c8e6377d56e6036a68e57b29d3e575d4bfe560858ce53bde67e4d4099de47ff537e4137ac7e3aa4360e3849698e3520091e32b6ebce0466f40dfa56737df0e1470de219390dcd3cf97dcc6b03fdba972abdb8b9fa6db38157fdb17a115da208f12d97d8e5bd91e700dd70b91ead6d2720ad6aa6eaed5669d3bd4f474f5d40d082cd2f4a8c9d2d98212d1e233f0d1154594d06dac55cff60aedcf007eb0cd88a925cd679067cd1e63bdcbb32b5bcb48cbdb
  | 7, 7 => 0xffd52eb8fe4105c2fe3e28e3fde9799dfd28e004fb3a3c78fb3a3182fa87ee04fa7ade33fa61d661f88a6de2f75b0d17f69a75cff5cad5e3f5bee625f574474bf494a606f45fc54ff3e928d1f3bf6d37f3991c26f264f621f19517ea
  | 8, 0 => 0x26b675c32629e4ba2617efd5254a64ef25050bbd24ad4d7724582c842406283b224ab559224177ba20e76f1520d44a15207832041f1de2f31dedaf2f1cf51ab41cca14431c4f9d401bfa5e071a8a871e1a69146e19cec221191da051190b69dc19056fde1804c8c517beeb92168f19c1165c071915ecdf7b15c9f8f415bea2f31526407d13741cbf12afea60127e08431203cd3d11f56dd8118dea88113e8acd100673930fd78a7a0fc3b1df0fb337cb0ebc67fb0e6d5e210dd52f760c773f860bec28f30b0609310a944c7d0a6e173a09bf261d09b19a35098576310674480d04dcbd24029f3d0302364b0c01dbcf0800ebb03300e490f200be36b10028e6e6
  | 8, 1 => 0x4fb656414f5e5f244efcab694d1f0d0a4beff0934b7de220493fdda947aa8650479eb2bf4729fcca46e7186a460f7327454ab35b451890474464ac9d428905764273a13c426ce2424210a9cf41af37b4416b83fa40c7e70740bb73743ecda47d3e70b6583e5b36bf3d421e443c82caf53c1a0eb13b7a38d33b1380523ab9038338b598033794f8c7378e462f37839df3373450f136b8da2f368ed37d3674907336650291351f28e73517af453396ca93326090e231e4c1ee302c15b82ee480802e9a7ba42e8161812e615bc42e47492a2db352fc2adb030f2a4c6ab92a4383fa2a134ad929fa667029c14690299e18fb292cd5a028c93b4a28a63d6f27700177
  | 8, 2 => 0x6db13d6a6d7021b16d3d86646ce1db266c2af9786be59fe46bdfc9916ba28d866b6945db69dfd86269a020e96990f250698745fb6905f1de670c27f965dd194a658d4dec6589e6d0653f837665241277650d018564fe0ced63e0daa3632cf8986256236e623d59bb61693307615fcb7160de9ed75f7d37875f09e6af5f0070025ec4e5225e76f40d5e46c38d5e10b92b5dd1ec855cd9d4965cd85bc05ccd19515ab1743c5a3189ca58afec95586cdc5d5843cc145709eed656f6dacc56e4d51855eec6f454faa4b654b7c9be549db724547a381d53af9a6d53a138d5536d36bc53064a7252f4ce4052d9dbb352c7434051e8ca485146eedb50a5f51e50a438ce
  | 8, 3 => 0x8552cf17848e733984554d6183f51b858379858d82912c5381a96b4a81825f16815d8ac980bf2f2980761e00805cdfa17fd0a08c7f4c37c27f07cb617eb1fcf27e66cd0b7e439ce07e29b6107e29734e7df89e587dbe67387c5139427bf5a68f7ba151157b71e4607b6994847b4f81ea7b0689127b0410d47a73dcc57a72d59579eac4a4796de2c778a399947885f9ca77b1e1af775fe21d7703944876f5200b7656ba3b75ae762f75a33844757c98e97546e97a74c128e3744b2fc673f2d57473d3da2d739aba4d736600f472f0848b716e180b715d841071246430709f29e0709007b36ffb47d66ff842d26fdeeb236efb5b9c6ecbe70b6def1a866ddf9bf8
  | 8, 4 => 0xa7ed7759a7b45779a7a3524ca787170ba6c36e48a64c4c6fa615137aa6132c8fa54897d8a3bc95ada23e0734a1f93924a1dd5d1fa0580e3aa02f27bea0191daaa011c4b79fdffdca9efa078e9e7fde839d88b8ae9cbba7049c702a6a9b1796dd9af4a6149ac5a49b9a24df7599f3538199e605dd98a02c33971b78fa971576b396d0746a96bfd52d95cf9faa95beaa3695a8cac1958eb82793ef512a92b76c1d92271bc392251e76916cbbed9036465c8fedac6c8ed83cbc8dbb17a38d8d8c8c8d7050208cf9d90f8cf5db518cbc55858ca08ee28bf1b7e08bd5dd3d8af104c38a80765f898adeb0873abcfc86fa61e7869920c38679d8ee85d3a58185d2e5c4
  | 8, 5 => 0xc78ef939c78e6c5ac74fc98cc749d4ecc6c4a684c66be3ffc647bb61c5abd254c577fa23c4fea445c43ae79cc401c7bcc28895cfc2838668c24a4dcbc23db30dc1c961a3c1c7c6d9c1a17268c1162fb5c0eaf36bc0b1d38bc0847af0c058511fbf6f06c6be46a967be3cff8dbd65de7abd29a123bceb6dddbc61b383bbe65413bb73ec4ebaf6b536b94a71c2b917cd8fb91526ddb8d96746b8c5c946b8a6039ab7f3667ab76a8e48b7304f88b6e81122b6c6f64cb6b87180b5416367b3a83e66b36f1e86b2eae545b29d1a79af22ab5caec60e88ae7733f6ae2e8767adb40031ad50cfe1ac905a35ac857047ab623f55aaab0016aaaa1b96a9167427a8d2b317
  | 8, 6 => 0xe527729ee4ee52bee48b24f7e3db6be9e3bc4c74e39c45fae2a2b535e2699555e145aa89dffc3c88dff6d8e6dfeb0891df995cf2df752a01df40a40bdf333469df23b7b0deea97d0ded08536dd2676c2dd1466bbdcdb46dbdcae7700dc0897e0db9571fcdb78bcafdb22e5a3db1011a3da67c8b7da3bba91d9ce1a0cd92f797bd8f8205fd8a178c2d8a058a1d85ec19bd76b586dd744e4e4d7202886d4cda1f0d4950c5cd4029aa7d3cc1155d2ef6187d12c9509d127475fd0a58c92cfece1f4cf7e006acf476480cf2bfc21cf1ff9efcf1dfca2cd75390ecd087d4bcb9ed109cb56f0a8cb4cccc0cad798a1caa8a944c8e4a6bbc894752ec88e04d1c8056c20
  | 8, 7 => 0xff4ee851ff1600c5fe1aa226fd95197efd5e2e2ffc959272fbdf11d5fb7f6cb6faea3f8cfa3b72c5fa227f4ffa21c40afa15893bf9305a69f886cad6f7705476f65a6128f6434feef5d284e5f5c31063f59dd27af589f083f50052a3f4ea3e47f3f7ad9df2d80fa1f19e7e90f18e3f7cf1585dc2f0cb414af09436ceefced22eef8f5aa1ef56e089ef463ff4ef3b14b5ee43f5cfee41d0e4ee40ed3bed4cb68ced407379ecc251f9ec3b263cec02065ceba772bfeb6e52dfe9b0e5b2e98d012ee95cc9d1e93f53c7e90c618ae8509b6ce816f027e815afe5e7b46f4be7919837e646e807e5c574c0e5b3348ae548998e
  | 9, 0 => 0xf98822def7e6f7f4f1b3c92fe77c9626dec9a6b6d54d50f2d292fa8ecd3d5fe9c56e85b2c2f82f95aa83b7faa68b9523904481bd803527297be7163e7b9511f56992b6f763e0daa3475dbbe83f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf124019d9378515d5932113753dcd12859ef00ebf39420a79ceff0542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x820d5610c9400810c9620d5400
  | 6, 0 => 0x1c8354023000001e620d5300000c9620d530000000210802020010463105301000d5610c93000000000084102001181004130000000610c92010000032012201000003240a201000c9620d5300000d5610c9300001c835412300000d5610c93000000032080202000000008410200000018c8201001006110130000000460c92010000032402201000000000a103000d5610c9300000c9620d530000006620d530000188624d530000000600c92010000000000002
  | 7, 0 => 0x620d520000000460c92010000003802200000000000000400000610c9201000000000a102000000000a10200000008062000000042508200000000080a20000000008812010000003802201000000000000200000464402010000036085201000000000e10200000621012010000000000001000000000000100000000000000000010041200000006540a20000000354c9200000000000610200000621012000000000000001000000000a10200000068d5200000000088520000000009092000000060085200000006540a200
  | 7, 1 => 0x3881201000000000e1020000036041201000000000000000000000000020000000080102000004140a201000002640620100000460c920100000018812010000003806201000000000a102000003540220000000008122000000010041200000000388520000000631012010000003909200000000000a10200000008c9201000005640a20100000000000010000000000000000000080a200000000000000400000018852000000042406200000000000e1020000046085200000003540220000000038122000000021085201
  | 7, 2 => 0x3540a2000000000806201000000001610200000000000040000046440201000000381220000000620d52000000062101201000002108520000000000000000000004901201000000000610200000354062000000001812200000000380a20000000460412000000000000002000006008520100000460c920000000324062010000002901201000000180a200000000000a100000000000000400000611012000000004905201000000000000400000028122010000000000004000000380620000000000841020000000000004
  | 7, 3 => 0x62101200000006008520000000029012000000003806201000000000000100000260412000000042508201000000000e101000006050420000000000000040000041105200000000000000100000610c920000000600c92000000000000000000004604120000000000000040000002812200000000000000000000000000000000040101200000000000e101000006540a200000000000000200000411052010000035412200000006310120000000000000010000003802201000002604120000000000c8102
  | 7, 4 => 0x80102000000380220100000000c4101000000000000400000000000000000000006102000000080620100000104122010000010041200000006540a2000000000000004000003241220000000354c9200000000000a1000000000000004000003548120000000000c81020000042508200000002041220000000000000040000026402201000001040a2010000000148102000000000000400000028c92000000035501200000000288120000000049012000000020081200000000000a10100000008852010000046440200
  | 7, 5 => 0x610c920000000038062010000002885200000000004810200000000000000000002909200000000000000100000354022000000000000002000000081220000000411052010000000000004000000008410200000610c9200000000000000100000610c9201000000000000100000028022000000003885201000000000e1020000000000000000000000000200000000021020000000000000000004608520000000000000010000001885201000000000000100000620d5200000000000000400000000000040000000909201
  | 7, 6 => 0x381220100000000000010000000000001000000380a200000004604120000000000000020000000084102000000000000400000000000010000002806200000000380220000000611012010000002881201000000380a2010000000084102000006110120000000200812000000000084102000000000000400000039092010000020081201000003548520000000460c920000000214122000000000806200000003550920000000624d520000000049092000000000080102000004240620100000000000040000000000001
  | 7, 7 => 0x400000028022010000003806200000000000000200000000000000000032412201000004608520100000620d5200000000000a102000003540a20000000028122000000000000002000006310520100000621012000000026041200000000000000000000000000010000000000000000000000000100000028c9201000000000000200000100412010000000000002000000381220000000210852000000000000000000000084120000000354c92000000010041201000003540620000000018122000000020412201
  | 7, 8 => 0x611012010000020081201000006050420000000610c9201000000008410200000000c810100000600852000000000002102000005640a2010000061101200000000014810200000000000010000000000004000006050420000000038412000000046440200000006540a2000000062101200000000000000100000104062000000000812201000004110520100000611012000000000148102000006050420100000600c920000000401012010000000000002000000000e1020000035412200000004010120000000610c9201
  | 7, 9 => 0xe102000000000610200000260412010000041105200000000000000200000460852000000003812201000000000000100000000c810200000610c920000000210852010000000000001000004604120100000620d5200000000000000000000000000000000010041201000004250820000000000c910100000018122010000000002102000000380a201000004604120100000000000040000026402200000000000a101000000380220000000621052000000002806201000002008120100000000061020000000000000
  | 7, 10 => 0x3604120000000028852010000000812201000000381220000000600c92000000000000001000002008120000000000000040000000000004000000000610200000068d5200000000090520100000600c920100000354c920000000018122000000040101201000000080a20100000000000000000000000001000000000a101000000000a1000000000002102000006540a200000002604120100000605042000000046085201000000000000400000401012000000046440201000000000a10000000260412010000000002102
  | 7, 11 => 0x1812201000000290920100000621012010000046085200000000380a20100000354022000000046041201000004140620100000210852000000000080102000000180a201000000008010200000460c920000000611012010000000000000000000000a102000000380220000000620d52000000000000000000006008520100000000061020000036085200000005640a201000001004120000000214122010000000000004000000000000200000009012010000000806200000006050420100000068d52000000000000002
  | 7, 12 => 0x460412000000060085200000000180a2000000000901200000006110120000000000000010000035412200000003540620000000600c920100000000841020000000000002000004010120100000264062000000000000001000003540a200000000281220000000000000040000000000001000000390120100000038062000000026041201000000081220000000000841020000001901201000000490920100000000000010000003812201000000000a1020000021085201000000080a20000000425082010000003905201
  | 7, 13 => 0xa100000005640a201000003544120000000000000000000010412200000000000210200000610c9200000006540a200000002604120000000460c9200000001040a200000004250820000000460c920100000600c9201000000381220000000260412000000000000001000000084120100000210852000000060085201000000000000100000008c920000000464402000000000000004000000181220000000621012010000000881200000006540a20000000621012000000060504201000000380a2000000000000000
  | 7, 14 => 0x200812000000003841201000000000000100000605042000000002812201000000388120000000000c8102000000000000400000000c8102000001040620100000324062000000001881200000000000000100000600c9200000000000000100000039012000000041105200000004010120000000000021020000000000001000004608520100000425082010000001901200
  | 8, 0 => 0x6100000000010410100000000061000000000002101000000000a10100000000061010000000000001000000001210000000000c510000000000411000000000002101000000000610100000000000040000000101101000000000000100000001001010000000109101000000001210000000000000040000000002101000000010110000000000000000000000085100000000000000400000000411010000000002100000000000000000000000000040000000101100000000000000200000000411010000000002100
  | 8, 1 => 0x100100000000000e1010000000084101000000000210000000000061010000000002100000000000a100000000000a100000000000610100000000000010000000000000000000000e10100000001051010000000000000000000000a100000000000610100000000021010000000040101000000000210100000000000010000000109100000000000000400000000121010000000000002000000000e10000000000841000000000012101000000000e1000000000000000000000000a10100000000000010000000080100
  | 8, 2 => 0xa1010000000012101000000000000200000000c110000000000061000000000002100000000004010000000000000010000000006101000000010110100000000021000000000085101000000000e1010000000000004000000000a100000000000210000000000d51000000000006101000000001210000000000c91000000000104100000000010110100000000d51000000000041101000000001210000000000d51000000000012100000000000000400000000811000000000000004000000000a1000000000041101
  | 8, 3 => 0x21020000000101100000000000a101000000000e1000000000002101000000000e1000000000006100000000000210100000000061000000000105101000000010d1000000000081101000000000e1000000000000004000000000000100000000000000000000002100000000000000400000000c510000000000411000000000006100000000000210100000000c9100000000010810000000000121010000000084101000000000e100000000000000200000000000020000000000004000000000e1000000000000001
  | 8, 4 => 0x10110000000000061010000000012101000000000e101000000000000200000000000000000000000002000000000e100000000000000200000000061010000000012100000000000210000000000000040000000002100000000000000200000000c910000000000000040000000006100000000001210100000000c910100000000000020000000000004000000000000400000000000020000000002102000000000a100000000000000200000000851000000000000004000000000000400000000021010000000006100
  | 8, 5 => 0x1000000000e100000000010d10100000000000020000000002101000000000000400000000021020000000000004000000000a1000000000109100000000000e1020000000006100000000000a1010000000000000000000000e101000000000000200000000061020000000000002000000000000200000001081010000000084101000000000000400000000000000000000006101000000000e101000000000610200000001051000000000000002000000010510000000000c510000000000c91000000000080100
  | 8, 6 => 0xc1100000000000a100000000008110000000000121000000000000001000000000e101000000008110000000001041000000000000001000000000a10100000000c1101000000000a100000000000000100000000021000000000000002000000000210000000000d5100000000001210000000000000020000000104101000000000210200000000d5100000000001210000000000061000000000000002000000000000000000001001000000000000000000000000210100000000000000000000002100000000000a100
  | 8, 7 => 0x21000000000002100000000000e10000000000061020000000012101000000000e101000000000000200000000061010000000000001000000001210100000000061000000000000000000000004010000000000841000000000040100000000000610100000000061020000000085101000000000000200000001081010000000002101000000000a1010000000002101000000000000000000000000040000000000004000000001210100000000c91010000000002100000000000a10100000000000020000000002102
  | 8, 8 => 0x2000000000000200000000000000000000000002000000001210000000000c9100000000010d101000000000e1010000000000001000000000e101000000000e1000000000109101000000000a1000000000006101000000000000200000000061000000000000000000000000610200000000121010000000080102000000000000000000000d510000000001081010000000041100000000000000400000000c9101000000000a10100000000c11000000000105101000000000610000000000c51010000000000004
  | 8, 9 => 0xd510000000000121000000000000000000000000a101000000000210100000000d510000000001081000000000012100000000000000200000000000040000000085100000000000a1000000000000000000000000a100000000000000200000000d510000000000811000000000012100000000008110100000000000010000000006100000000004110000000000121010000000002101000000000e1000000000108100000000000a10000000000c510100000000061000000000101100000000010d1000000000006100
  | 8, 10 => 0x2000000000a102000000000610100000000021000000000000002000000000000200000000021000000000012101000000010910100000000d5100000000000a101000000010910100000000000000000000000002000000000000400000000d51000000000012100000000000a1010000000084102000000010910000000000000000000000080100000000010d100000000000a10000000000c1101000000000a10000000000c510100000000401010000000105100000000000000100000000121000000000000000
  | 8, 11 => 0xa10000000000811010000000000000000000001210100000000c5100000000010410000000000000000000000081101000000000000000000000061010000000000002000000000e10200000000000000000000002100000000000a100000000000610100000000021010000000012100000000001210100000000000010000000000002000000000e102000000000000400000000000020000000100100000000000a10200000000000020000000002100000000000e10100000000121010000000000002000000000a101
  | 8, 12 => 0x2000000000000200000000000020000000000001000000000a1010000000085100000000000a1020000000080101000000000000100000000c1101000000000e10000000000021020000000000004000000010910000000000000040000000006100000000000e1000000000040100000000000e1000000000000001000000000e10100000000021010000000006100000000000610000000000000040000000006100000000000000200000000c9101000000000a100000000008510100000000841000000000012100
  | 8, 13 => 0xd51000000000012100000000000a102000000000e101000000000210100000000000020000000000002000000000e1020000000080101000000000610100000000121010000000081100000000000000100000000000020000000104100000000000a10000000000d5100000000001210000000000c910000000000121010000000000002000000000e102000000000a102000000000210000000000000020000000000001000000000000200000001041000000000041100000000000a1010000000000001000000000a100
  | 8, 14 => 0x10000000000004000000000a100000000008410000000001081000000000085101000000000a101000000000000100000000c110000000000c810200000000121010000000006100000000010410100000000d510000000000121000000000000002000000000e1020000000000004000000000e1000000000006100000000010110100000000000020000000085100000000010110000000000801000000000002100000000000a101000000000a1000000000100101000000000a1020000000000001
  | 8, 15 => 0x1000000000a101000000000e10000000000c910100000000d510000000001001000000000000002000000008010100000000121000000000006100000000000e1010000000105100000000000000200000000000020000000100101000000010d10000000000000020000000006101000000010d10100000000d510000000000401010000000012100000000000610200000000121000000000002100000000010910000000001051010000000000002
  | 9, 0 => 0x1000000000000100000000000010000000000001000000000000000000000000000000000000000000000000000100000000000010000000000000000000000000000000000000000000000000001000000000000000000000000000000000000001000000000000000000000000020000000000000000000000000200000000000010000000000000000000000000100000000000020000000000000000000000000200000000000010000000000002000000000000100000000000010000000000000
  | 9, 1 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_95 roots_95 9 s ws hint
  | 1 => checkCutEntry dom_63 roots_63 9 s ws hint
  | 2 => checkCutEntry dom_119 roots_119 8 s ws hint
  | 3 => checkCutEntry dom_31 roots_31 7 s ws hint
  | 4 => checkCutEntry dom_111 roots_111 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 48 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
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
private theorem z7_320 : ∀ i, 320 ≤ i → i < 333 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 320 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 333 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split z7_288 (range_split z7_304 z7_320)))))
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
private theorem z8_288 : ∀ i, 288 ≤ i → i < 292 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 4 288 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 292 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 (range_split z8_192 z8_208))) (range_split (range_split z8_224 z8_240) (range_split z8_256 (range_split z8_272 z8_288)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 26 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 10 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 26 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (25418065224757193984835219065017432063 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 6]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [10, 2]⟩, ⟨.or, [1, 11]⟩, ⟨.and, [9, 12]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [0, 14]⟩, ⟨.and, [13, 15]⟩, ⟨.not, [16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_97123__k11_aux

theorem PEqualNP.Outside.V_meta_97123__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (25418065224757193984835219065017432063 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (25418065224757193984835219065017432063 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_97123__k11_aux.upper, PEqualNP.Outside.V_meta_97123__k11_aux.lower⟩
