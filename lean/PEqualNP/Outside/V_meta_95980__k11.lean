import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_95980__k11_aux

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
def goal_31 : Nat := 0x151f555f151f555f151f555f151f555f151f555f151f555f151f555f151f555f
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0x333f333f3f3fffff333f333f3f3fffff333f333f3f3fffff333f333f3f3fffff
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_87 : Nat := 0xff00ff0000000000ff00ff
def goal_87 : Nat := 0x13135f5f13135f5f1f1f5f5f1f1f5f5f13135f5f13135f5f1f1f5f5f1f1f5f5f
def roots_87 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0x33333f3f3333ffff3f3f3f3f3f3fffff33333f3f3333ffff3f3f3f3f3f3fffff
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x111f111f151f555f111f111f151f555f111f111f151f555f111f111f151f555f
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0x1113555f1113555f151f555f151f555f1113555f1113555f151f555f151f555f
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0x11111f1f13135f5f1f1f1f1f1f1f5f5f11111f1f13135f5f1f1f1f1f1f1f5f5f
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0x111111ff113355ff11ff11ff55ff55ff111111ff113355ff11ff11ff55ff55ff
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0x3333333f3333ffff333f333f3f3fffff3333333f3333ffff333f333f3f3fffff
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x1111111f1113555f111f111f151f555f1111111f1113555f111f111f151f555f
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_31
def pairsG : List (Nat × Nat) := [(5, 1), (9, 1), (7, 3), (11, 3), (5, 4), (7, 6), (22, 6), (9, 8), (11, 10), (13, 12), (15, 14), (30, 14), (21, 17), (25, 17), (22, 18), (23, 19), (27, 19), (21, 20), (22, 20), (25, 24), (27, 26), (30, 26), (29, 28), (30, 28)]
def r1sG : List Nat := [5, 9, 7, 11, 5, 7, 22, 9, 11, 13, 15, 30, 21, 25, 22, 23, 27, 21, 22, 25, 27, 30, 29, 30]
def r2sG : List Nat := [1, 1, 3, 3, 4, 6, 6, 8, 10, 12, 14, 14, 17, 17, 18, 19, 19, 20, 20, 24, 26, 26, 28, 28]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [16557350650113]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x82a4bdde
  | 5, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ccccccccff00ff00f0f0f0f0cccc0000aaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x56a05
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff840b5cd6cf92f8ae6de75b5c8405bb7bf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff00031cd6cf80f80c60e7031c00001b00f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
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
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 6 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 6 := S_31.noCircuit

namespace S_62
def pairsG : List (Nat × Nat) := [(22, 6), (38, 6), (42, 10), (30, 14), (46, 14), (22, 18), (22, 20), (30, 26), (58, 26), (30, 28), (38, 34), (42, 34), (38, 36), (42, 40), (46, 44), (54, 50), (58, 50), (54, 52), (58, 56), (62, 60)]
def r1sG : List Nat := [22, 38, 42, 30, 46, 22, 22, 30, 58, 30, 38, 42, 38, 42, 46, 54, 58, 54, 58, 62]
def r2sG : List Nat := [6, 6, 10, 14, 14, 18, 20, 26, 26, 28, 34, 34, 36, 40, 44, 50, 50, 52, 56, 60]
def mpG : Nat := 0xfffff
def pool6G : List Nat := [68437049476614]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5555555500000000aaaa0000aaaa000154015401540154028282828282828284444444444444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffd16f83e9d6b9cad6fbfffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc00f83e0c639ca525b18dbf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 20 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 20 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_62 == dom_62) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 6 := by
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

theorem low_62 : Lower dom_62 roots_62 goal_62 6 := S_62.noCircuit

namespace S_87
def pairsG : List (Nat × Nat) := [(5, 1), (7, 3), (5, 4), (7, 6), (22, 6), (21, 17), (22, 18), (82, 18), (23, 19), (83, 19), (21, 20), (22, 20), (69, 65), (82, 66), (71, 67), (83, 67), (69, 68), (71, 70), (86, 70), (82, 80), (83, 81), (85, 81), (85, 84), (86, 84)]
def r1sG : List Nat := [5, 7, 5, 7, 22, 21, 22, 82, 23, 83, 21, 22, 69, 82, 71, 83, 69, 71, 86, 82, 83, 85, 85, 86]
def r2sG : List Nat := [1, 3, 4, 6, 6, 17, 18, 18, 19, 19, 20, 20, 65, 66, 67, 67, 68, 70, 70, 80, 81, 81, 84, 84]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [25387937628417]
def xsM : List Nat := roots_87.map (· &&& dom_87)
def goalM : Nat := goal_87 &&& dom_87
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xdbae3850
  | 5, 0 => 0xa038f174
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000ff0000cc00cc0000000000cc00ccf000f00000000000f000f0cc00000000000000cc0000aa00aa0000000000aa00aaff00ff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x57085
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 88 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfcaff09eebdae75d7f9cabd073d72ffff280
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf80fe006e3dac70c1c0003c030d323fff000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_87 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_87 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_87 == dom_87) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_87 goalM u ys) : RunD dom_87 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_87 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_87 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_87 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_87 roots_87 goal_87 6 := by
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

theorem low_87 : Lower dom_87 roots_87 goal_87 6 := S_87.noCircuit

def isoMv_118 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)]
theorem low_118 : Lower dom_118 roots_118 goal_118 6 :=
  lower_iso isoMv_118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62

theorem low_63 : Lower dom_63 roots_63 goal_63 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaa, 4, 5)] (by decide +kernel) (by decide +kernel) low_62

theorem low_95 : Lower dom_95 roots_95 goal_95 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff0000000000ff00ff00, 1, 9)] (by decide +kernel) (by decide +kernel) low_87

namespace S_119
def pairsG : List (Nat × Nat) := [(5, 1), (7, 3), (5, 4), (7, 6), (22, 6), (38, 6), (21, 17), (22, 18), (82, 18), (23, 19), (83, 19), (21, 20), (22, 20), (37, 33), (38, 34), (39, 35), (37, 36), (38, 36), (53, 49), (113, 49), (54, 50), (114, 50), (55, 51), (115, 51), (53, 52), (54, 52), (69, 65), (82, 66), (71, 67), (83, 67), (69, 68), (71, 70), (86, 70), (102, 70), (82, 80), (83, 81), (85, 81), (113, 81), (85, 84), (86, 84), (101, 97), (113, 97), (102, 98), (114, 98), (103, 99), (115, 99), (101, 100), (102, 100), (113, 112), (114, 112), (117, 116), (118, 116)]
def r1sG : List Nat := [5, 7, 5, 7, 22, 38, 21, 22, 82, 23, 83, 21, 22, 37, 38, 39, 37, 38, 53, 113, 54, 114, 55, 115, 53, 54, 69, 82, 71, 83, 69, 71, 86, 102, 82, 83, 85, 113, 85, 86, 101, 113, 102, 114, 103, 115, 101, 102, 113, 114, 117, 118]
def r2sG : List Nat := [1, 3, 4, 6, 6, 6, 17, 18, 18, 19, 19, 20, 20, 33, 34, 35, 36, 36, 49, 49, 50, 50, 51, 51, 52, 52, 65, 66, 67, 67, 68, 70, 70, 70, 80, 81, 81, 81, 84, 84, 97, 97, 98, 98, 99, 99, 100, 100, 112, 112, 116, 116]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [60710285541633]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 4 => 1
  | 5 => 18
  | 6 => 75
  | 7 => 34
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x796e381
  | 5, 0 => 0xd987544ed00fa918ce233f9dc3a4f1bdbecfb25cb9a5c0a3b5311be4b2ec66f36d190d2c612ec47960793fbf567f14964ad35a7e4abd9b6040d92f5537ef48042dee137e1d2eef65
  | 6, 0 => 0xd52f0985d3ddc970d2e2d68ad1b30fc8cb9d15c7c6ff8b21bc070673b91d70d1b726baddb4df1b52b209528db0ad840bad0d4935aae28f8daac70fb7a8f4d29fa1dbf5849ee3c44e9d85a9549283a986924cf0968f9d38368d9317068b6620fa85c3903d7e28771e7c9473127b0c3a3c79e044d47361db946bfe2a846a9bc5cf68a04e1868190a0764980b295abe33c858e7260f54e35e654fb56d7a4edae85f4d8ab3d24c026c3249d7b28a47f3807d452daa49434140ce3e53fa0f3cd936b83b9a1fb93b0fcc9437ef480433edb38d31a15090280a682423e6a55f21bbebb71d3cd2b51b8e7ccf135bf421129ca1ab09264cc00861fe9d016bcec9008465ad
  | 6, 1 => 0xfee325e5fcf6bc6afcb86c3df8ebe836f77cd722eb787581eb775839e422cd46df952a18da2b37cdd59740f0
  | 7, 0 => 0xfee325e5fe93ff06f8ad5c21f8739231eda32f29e1bfe3c0dcd4d7f1da8dfe87d3ddc970c5580fd0ae8b2317ad0d49359c3a8c3987baa2dc85e85c6379675eb67364ddb36fad8d066c19aef86ad3d4086981f9dd66c2c4d16502e0db64980b2963548af55fbc4a4a5b2202474c026c32292c55cc23e6a55f200bb9b715eddc0214543f840c0f5fe5
  | 8, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000ff00ff00000000f000f000f000f000f000f000f000f0ff000000ff000000f0000000f00000330033003300330033003300330033ff00ff00f0000000ff00ff00f00000ff00f000ff00f000f000f000f000f0cc00cc00cc00cc00cc00cc00cc00ccaa00aa00aa00aa00aa00aa00aa00aa
  | 0, 1 => 0xee00aa00ee00aa00ee00aa00ee00aaaa00aa00aa00aa00a000a000a000a0cc00cc00cc000000cc00cc00cc0000ff000000ff00000000000000000000ff000000ff000000ff000000ff0000ff00ff0000000000f000f000000000cc00cc00cc00cc00c000c000c000c0ff000000ff000000c0000000c00000
  | 0, 2 => 0xf000f000f000f000f000f000f000ff0000000f0000000f0000000f0000000000000ff00ff0000000000ff00ffff00ff00cc000000ff00ff00cc0000ff00cc0000000000ff00cc00000000cc000000cc000000cc000000cc0000ff00ff00ff00ff0000000000000000550055005500550055005500550055
  | 0, 3 => 0xf000f000f000f00000000000000000ff00ff00ff00ff00f000f000f000f00000ff000000ff000000ff000000ffff00ff00ff000000ff00ff00ff0000ff00ff00ff00ff00ff000000ff0000ff00cc00ff00cc0000000000000000ff000000ff000000cc000000cc00000000ff000000ff000f00ff000f00ff
  | 0, 4 => 0xff00ff00ff00ff00c000c000c000c0e000e000e000e000e000e000e000e0ff00cc00ff00cc00ff00cc00ff00cc0000000000000000ff00ff00ff00ffff00ff00ff00ff000000ff000000ffcc00c000cc00c000cc00c000cc00c0ee00ee00ee00ee0000000000000000ff00aa00ff00aa0000000000000000
  | 0, 5 => 0xff00f000ff00f000ff00f000ff00f00f000f000f000f0000000000000000ff00ff00ff00000000000000000000ff00f000ff00f000000000000000000000ff000000ff00ff00ff00ff00ff00000000000000000f000f000f000f0000000000000000ff000000ff0000ff00ff00ff00ff00f0000000f00000
  | 0, 6 => 0xff000000cc000000ff000000cc0000ff00ff00ff00ff00cc00cc00cc00cccc00cc00cc00cc0000000000000000fc00fc00fc00fc00fc00fc00fc00fcc000c000c000c000c000c000c000c0f000f000f000f000ff00ff00ff00ffff00aa00ff00aa00ff00aa00ff00aaff00ff00cc00cc0000000000000000
  | 0, 7 => 0xfa00fa00fa00fa00fa00fa00fa00faff00ff00ff00ff00aa00aa00aa00aaff00ff00ff00ff00ff00ff00000000ee00ee00ee00ee00ee00ee00ee00eeff00ff00f000f000ff00ff00f000f0ff00ff00aa00aa00ff00ff00aa00aaff00ff00cc00cc00ff00ff00cc00ccee000000ee000000ee000000ee0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc20404
  | 5, 0, 0 => 0x1c614901470960405185040555418100c54c6480454718505051c63c1314318100c51c6141394628504051cb189394718d00c52c6289014718504051c604801471850045
  | 5, 0, 1 => 0x1c604061471410175
  | 6, 0, 0 => 0x1cb18102061cb78101f600718504052de18101561c605200c61cb78605061cb18100c61c604074c61c658100c670718100c61db18100c61c614101161cb18010c61cb18101a650b18101161c60590116
  | 6, 0, 1 => 0x2c605055161cb98101161c6040751690b18101561de18504061e519201161cb18102369072c605061c60408dd61cb18011161c600475161cb1a201161cb78101761cb78624061cb18102161cb1850406
  | 6, 0, 2 => 0x1cb18103061cb18140c61ef58101161cb18d01161cb78600461cb0405ee61cb18102d61cb18102c62c10175516ac72c604061cb18102a61cba4604061cb0505d161cb1a804069072c101761cb1819c06
  | 6, 0, 3 => 0x1cb1b603569072c604062c6004551690718101d62de18a04061cb19011161cb0405cc69072c600461cbd3301161cb18f0516c872c604061f118100c61cb78604061de18101d62c604054c60cb1810116
  | 6, 0, 4 => 0x1cb0405d161cb18901161c101775161c6e0101161cb18102e618101d55161cb08604061cb0045d161c605075161f718101161cb78604e6
  | 7, 0, 0 => 0x1cb1bc04045c794b18101171cb18101d45c01cb18101161cb19604045c01c604075167072c604045c72c6d8101171db2c604045c01cb1801116ec72c604045c01cb18100c61cb18101745c72c604045f7e872c604045f91cb1810117
  | 7, 0, 1 => 0x1cbfc604045c7c4b181011700b18101545801cb18141161cbd0604045c72c604047570241cb1810187bcb18101179072c604045c01cb78604061cb181f8045c72de18101171cb181cc045c72c60520117f472c604045c72c60401117
  | 7, 0, 2 => 0x72c101745872c604044c7
  | 8, 0, 0 => 0x1cb1810116
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff2203ffe020cd5d3d757fafff2afd2bfc1fd054370450d2845ffff303fffaf0fffffffffffffabc8fbaf2d7ba57378f5cdae4f
  | 0, 1 => 0xf7bfdfffdbfdf57378f5cdae4fabc8f2af2d7b0f2afd28a80500f2afd2bfc1fd0fff2203ffe020abc8fbaf2d7baf2afd2af81790
  | 0, 2 => 0x32a2c28a80500c00d103541ad0000ddfc001fdffffaf2bfff7b0fbe2203fec020a288d2af01790ffffffca80500a8c870a3251b0
  | 0, 3 => 0xcd5d3d4000000fffffffffffff0d502d403e02ffffff2bfffff0ffffffffc1fd0fbeffb8a80500f2afd2af817900d502d403e02f
  | 0, 4 => 0xffffffefad7bacd5d3d757fafffbeffbbfedffa000000357faffffffffcabe52fabc8fbaf2d7baffffffca80500f7bfdfca80500
  | 0, 5 => 0xfffffffffffff32a2c28a80500fffff28a80500ffffffca805000d502d757faff00000000000000000003541ad0ffffffffc1fd0
  | 0, 6 => 0xf2aad2bfc1790ffffffefad7baabc8fb8a00500efddffff7ffff894839252d2bacd5d3d757fafff7bfdfffdbfdffffafb8a80500
  | 0, 7 => 0xdf7fbf7dffeffffffffdedaf4ffffffffffe520fffffffffffffffff3d7fffafffff7af7ffee6ffffafbbfff7baf2afd2bfc1fd0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff0003ffe000cc0c3c303183cf00fc03001800fc3fc470f3845fffc003fff800fc0ffc303183c03c03b8f0c7ba0333834cca643
  | 0, 1 => 0x333834fca7c3033383400000003c0000f0c780f00fc00000000f00fc03fc1fc0fff000303000003c03b8000038f00fc00000000
  | 0, 2 => 0x33f3c3cfce7c3c00c003001800000fffc001ffffff0003ffe780f3c0003fcc0000000000f00780ffffffc000000fccc7cb3359bc
  | 0, 3 => 0xcc0c3c0000000fffffff03183c0ff03fc03e03fffffc03ffffc0ffffffffc1fc0f3cffb8000000f00fc00f007800ff03fcffe7ff
  | 0, 4 => 0xffffffc0000380000380000038f3cffbbfcdffa0000003ffffffffffffc03e03f0000380f007b803f3bbc000000f33fc34000000
  | 0, 5 => 0xfc0ffc3ff1ffc33f3c3c000000ffffc00000000fc0ffc00000000ff03ffffffff0000000fce7c30000003fc1fc0fffffff001800
  | 0, 6 => 0xf000003fc0780ffffffcf0c7ba03c03b8000000cfcc3fbf3dfbe0000380000038cc0c3c3fffffff33fc37fcbfc3fff03b8000000
  | 0, 7 => 0xcf3fbf7cfbe7fffffffccca643fffffffffe00003f3bbcfce7fbfffc3c3fff83cfff3837ffe643fff03bbffe7ba0003800fc07c0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 64 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 64 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 64 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 64 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 2
  | 6 => 21
  | 7 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x2de9e31d0136a487
  | 6, 0 => 0xf610c9ebedbd8510eda32f29e7ff289fe1bfe3c0d20785f6cb219187b73a2bf3a78444039b19da838f4cbc8c8552916384eb15407ceb13397763797b7326532f66c2c4d15fce0b35235584151b88201e0d9deeab
  | 7, 0 => 0xfdf919b2e37a9bc3b99b7f08b81bd132b16773e6ab989b5c92f883ab8381e5777fb503087ec2570e0e7a6fca
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x4c100c4100
  | 6, 0 => 0x10000100000000010000100000000000000100000000000000100000000000000000001000000000100000000010000100000
  | 7, 0 => 0x100001000010000100001000000000000000000000000100000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_87 roots_87 6 s ws hint
  | 1 => checkCutEntry dom_118 roots_118 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_87 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 18 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 18 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 75 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 75 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 34 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 34 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_119 goal_119 := by
    have h0 : isConstB dom_119 goal_119 = false := by decide +kernel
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

end S_119

theorem low_119 : Lower dom_119 roots_119 goal_119 9 := S_119.noCircuit

namespace S_123
def pairsG : List (Nat × Nat) := [(9, 1), (11, 3), (9, 8), (11, 10), (42, 10), (25, 17), (82, 18), (27, 19), (83, 19), (25, 24), (27, 26), (58, 26), (90, 26), (41, 33), (42, 34), (43, 35), (41, 40), (42, 40), (57, 49), (113, 49), (58, 50), (114, 50), (59, 51), (115, 51), (57, 56), (58, 56), (73, 65), (82, 66), (75, 67), (83, 67), (73, 72), (75, 74), (90, 74), (106, 74), (82, 80), (83, 81), (89, 81), (113, 81), (89, 88), (90, 88), (105, 97), (113, 97), (106, 98), (114, 98), (107, 99), (115, 99), (105, 104), (106, 104), (113, 112), (114, 112), (121, 120), (122, 120)]
def r1sG : List Nat := [9, 11, 9, 11, 42, 25, 82, 27, 83, 25, 27, 58, 90, 41, 42, 43, 41, 42, 57, 113, 58, 114, 59, 115, 57, 58, 73, 82, 75, 83, 73, 75, 90, 106, 82, 83, 89, 113, 89, 90, 105, 113, 106, 114, 107, 115, 105, 106, 113, 114, 121, 122]
def r2sG : List Nat := [1, 3, 8, 10, 10, 17, 18, 19, 19, 24, 26, 26, 26, 33, 34, 35, 40, 40, 49, 49, 50, 50, 51, 51, 56, 56, 65, 66, 67, 67, 72, 74, 74, 74, 80, 81, 81, 81, 88, 88, 97, 97, 98, 98, 99, 99, 104, 104, 112, 112, 120, 120]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [65125579030785]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 5 => 6
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x92395c137561ab3d6facd5836b288e8256716c1534acb5aa
  | 6, 0 => 0xd297004fcd1a06917dacd9be7561ab3d60d528e8569c0c2d41e4e9c020203355
  | 7, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000f0f0f0fc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c00f000f000f000f000f000f000f000ff0f0f0f000000000f0f0f0f00000000f000f000f000f000f000f000f000f00a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a3030303030303030303030303030303f0f00000f0f00000000000000000000
  | 0, 1 => 0xf0f00000f0f00000f0f00000f0ff0f00000f0f00000f0f00000f0f0000f0f0f0f0f0f0f0f000000000000000050505050505050505050505050505050000f0f00000f0f0f0f0f0f0f0f0f0f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x436905436205843625362705462505432105
  | 6, 0, 0 => 0x4362a064362ca64b369a604362054b362a6b3627a64b625a64b321a6
  | 7, 0, 0 => 0x4b362a6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xddfc0017efabc8fbaf2ddda32a2c28a80140fff2203ffe810cd5d3d757febf57378f5cda7af54370450d2225f2afd28a81140
  | 0, 1 => 0xd502d403e01ff2afd2bfc1fe0ffffffca81140a8c870a3258500d502d757eebf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffc001fff03c03b8f0ddda33f3c3cfce1e3fff0003ffe000cc0c3c3031e1c0333834cca1a3fc3fc470f2225f00fc00000000
  | 0, 1 => 0xff03fc03e01ff00fc03fc1fe0ffffffc000000fccc7cb335e5c0ff03ffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 13 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 13 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 13 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_123 == dom_123) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 8 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_123 goal_123 := by
    have h0 : isConstB dom_123 goal_123 = false := by decide +kernel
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

end S_123

theorem low_123 : Lower dom_123 roots_123 goal_123 8 := S_123.noCircuit

theorem low_126 : Lower dom_126 roots_126 goal_126 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x55005500550055005500550055005500, 34, 42)] (by decide +kernel) (by decide +kernel) low_118

namespace S_127
def pairsG : List (Nat × Nat) := [(5, 1), (9, 1), (7, 3), (11, 3), (5, 4), (7, 6), (22, 6), (38, 6), (9, 8), (11, 10), (42, 10), (13, 12), (15, 14), (30, 14), (46, 14), (21, 17), (25, 17), (22, 18), (82, 18), (23, 19), (27, 19), (83, 19), (21, 20), (22, 20), (25, 24), (27, 26), (30, 26), (58, 26), (90, 26), (29, 28), (30, 28), (37, 33), (41, 33), (38, 34), (42, 34), (39, 35), (43, 35), (37, 36), (38, 36), (41, 40), (42, 40), (45, 44), (46, 44), (53, 49), (57, 49), (113, 49), (54, 50), (58, 50), (114, 50), (55, 51), (59, 51), (115, 51), (53, 52), (54, 52), (57, 56), (58, 56), (61, 60), (62, 60), (69, 65), (73, 65), (82, 66), (71, 67), (75, 67), (83, 67), (69, 68), (71, 70), (86, 70), (102, 70), (73, 72), (75, 74), (90, 74), (106, 74), (77, 76), (79, 78), (94, 78), (110, 78), (82, 80), (83, 81), (85, 81), (89, 81), (113, 81), (85, 84), (86, 84), (89, 88), (90, 88), (93, 92), (94, 92), (101, 97), (105, 97), (113, 97), (102, 98), (106, 98), (114, 98), (103, 99), (107, 99), (115, 99), (101, 100), (102, 100), (105, 104), (106, 104), (109, 108), (110, 108), (113, 112), (114, 112), (117, 116), (118, 116), (121, 120), (122, 120), (125, 124), (126, 124)]
def r1sG : List Nat := [5, 9, 7, 11, 5, 7, 22, 38, 9, 11, 42, 13, 15, 30, 46, 21, 25, 22, 82, 23, 27, 83, 21, 22, 25, 27, 30, 58, 90, 29, 30, 37, 41, 38, 42, 39, 43, 37, 38, 41, 42, 45, 46, 53, 57, 113, 54, 58, 114, 55, 59, 115, 53, 54, 57, 58, 61, 62, 69, 73, 82, 71, 75, 83, 69, 71, 86, 102, 73, 75, 90, 106, 77, 79, 94, 110, 82, 83, 85, 89, 113, 85, 86, 89, 90, 93, 94, 101, 105, 113, 102, 106, 114, 103, 107, 115, 101, 102, 105, 106, 109, 110, 113, 114, 117, 118, 121, 122, 125, 126]
def r2sG : List Nat := [1, 1, 3, 3, 4, 6, 6, 6, 8, 10, 10, 12, 14, 14, 14, 17, 17, 18, 18, 19, 19, 19, 20, 20, 24, 26, 26, 26, 26, 28, 28, 33, 33, 34, 34, 35, 35, 36, 36, 40, 40, 44, 44, 49, 49, 49, 50, 50, 50, 51, 51, 51, 52, 52, 56, 56, 60, 60, 65, 65, 66, 67, 67, 67, 68, 70, 70, 70, 72, 74, 74, 74, 76, 78, 78, 78, 80, 81, 81, 81, 81, 84, 84, 88, 88, 92, 92, 97, 97, 97, 98, 98, 98, 99, 99, 99, 100, 100, 104, 104, 108, 108, 112, 112, 116, 116, 120, 120, 124, 124]
def mpG : Nat := 0x3fffffffffffffffffffffffffff
def pool6G : List Nat := [137977921601793]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 3 => 4
  | 4 => 18
  | 5 => 94
  | 6 => 288
  | 7 => 627
  | 8 => 462
  | 9 => 39
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x41c651bd3663cdd927e92a0f2378ceae
  | 4, 0 => 0xf5cb099af22cae0de8768fb3e64156ecc9bc5d54c4866114b9bcf27db0e35ee5b0bb5f6a93d02653926b1b168e514aad89e991287684ee02280bfea81c89abd71bec9fcb0149b8e2
  | 5, 0 => 0xa0029f689fee30689ed47f939ea8836d9bee8adb98dcec03979e3cdf97093ce396fe4b1096943049957290548adeec338535314a841c6188835953ad827c35ac824c1202807eff847f5e18567ed27b4b794059a279375dda77f9c36177e2499a72fe8cdd719670186c4b77d16a234ecd6944624067e4b748621c7b4360c0e7f8606d30735eeb5327576b9d60557246ef53a70ad751a5306050c82e2a4b38250c43adaf66407930f83e2ed3c03c390f1d3a8064493378ad7c3367c4142e152cf12df6a5242df22d7e2abd284828d9ffa528b2002a23e3ed9b1d58d8d912daf7e00c33cba10bc6c7130994d3c505b40aa605535eb904c096cb028c186e01e031e8
  | 5, 1 => 0xfcb5eb57fc5d9a3afbf84912fad3f59af6ecc7d6f2fb274ff2639194f019817ee84cf220e7a2bed2e4045936e2db8378e21c6e43dde9ffaedc5f169cd9349b7dd1e94429d0a677f3cc6734eac7c95019b934cd33b6530db4b12741f5b0cc5fb7ab1c3acfaa93da8ea9115186a7b1fc06a5a892ada128295a
  | 6, 0 => 0x397e622e3925c74f391221883701c37136a2ca3a3512ba5d33f9ea9b3336dcc032e3f68e328fcbcb31a915bf2ffe5ace2f8fd9cd2f1ac0802eb0045e2e7e6d952db2f07e2b65b95e291de2b52914e6ed28c3007727bfd2ad260e564c241bc6c0238381a32312db8f21ee252e21a06b762173f92b2107f2461e7a07051c36e85b1c2900e4192814791921eb53191eca1a186fef5517e4d12816eef7de16cb205315f7006e14b9567b12d9755b129ce1bf1209f9c211f7ef8910d38cc3102156000ffe09970fdb731b0f0f3cb10effdda30ef4ebd00ec8dc3a0e8ad1090d6931140bf3038b0953c6c50791e9120612861f054fd0020473840a035ab72800be866c
  | 6, 1 => 0x7294a5516e7844a06e235ca36c7a76186af1c80f6a86caf26a5a32546a1aaa71698e6e766912564667c2c1546667e4dc662d07496529410b631dcd3862df6a366222d0146114a4ec60a9e8ca604392e05f995f925e82f17b5e0fbf2e5e0cd01e5c30cb405bae56415ad224385ad0b0655a130f03598f55db57b96a3356950b3a5678d76f55fa996e5455b75c52fd9de851441884504794b54ecb33db4d2466b64c12d0f84c1045844b6e86ab4b3c61584a83895749dfe4e9489d18b3477bc5f246fdeeca46e6c5f646c982d0457bd88444d14004445455a543f1d3f5404ea8233fbff0d93faabde63e46afd83cf57e803bea29363b9824ed39a75c6b398bcd7e
  | 6, 2 => 0xade7d287ac3b234dabd5d225ab8f0718ab5e64d4ab1c3acfaa874ac8a958b609a86d3dfba6ca50e9a5ed45e4a5e8ce3ea5ce2931a4d1694da25cd1c1a2411aa7a18b9df5a0d943739ff70a919fc80c7c9f9f4a819f0c80889dd08a7c9bda8e5b9bbbf9df9b9fd4cc9b9fa4f499516233982dc7a89797b97f977f951092960d868e6b2eac8df969d88dc788c18d247e2e8d0b90438cdb9e198bc5b6998ad198a08a2eb0f688fa3f6486992f33857198aa84ce616b82fb428d824c120281f947f68030199d7e168f297dc1a40e7d49ff797c3e29a17a82b92e79823fe77982045c789afcba77f67972745827aa74543afa73d71976739ba86672f62af272ca965a
  | 6, 3 => 0xe98d77c1e98d10d8e96e9f4ce3d9bd11e3ce2064e22dd42ae1cd885ce0a4a5d7dfb8eed8ddf2b604ddcfb691dd2ce281dc1030b5db8862e2d9f91f1fd9dc4a7dd9b8a395d8b788b8d8af2b8bd7e1edacd60e5555d39ea536d37850c5d1a56614d16d663ecf704f44cf623e20cf03950ccd91cd1ecd68e7afccb8713fcc601cddcb9dab97cae9b532ca7ce1f7c99bd120c9389ebfc77a6a32c405e489c2b880f3c07562d1c001035dbf1e629abde59220bc1154b4bbb6a242bba45026baff9b11ba69dddcb98b35d6b9725cd8b928f451b91117eeb86fd1b8b7ea0aecb7db4eafb66ba7c2b4ed513fb42fafddb3c89801b2770509b269a181b1c02771b0b73a0b
  | 6, 4 => 0xff2394e9fed3f6a6fdd8e4b9fd3467e8fd2bd20afcefda4afc662fc1fc5c3695fc14dbe7faefec9cfaaa5b29f9ab8da1f95485aff93df4ecf932fd5ff75bebb9f6960041f221e254f12dfe9af0c1762df066e87df056ba0beff18b57eff06421efd8ea5aef72da85eefd551fec169830eaf52d9dea5ded5ce9d5331be9b7bc30
  | 7, 0 => 0x1a37bb6719f8338419a6744819823eb5193520121911154b18cfe43317c4581e17bead3c1795eb4117715d78166030cc165ad6cc15c72b3c14ea12141424bc5813eb55f313a9910b1396758c12fb564b12bcf349124acf14122fa1ca1129b4bb10f22dff10e7d600102468680f8e5a3f0f7635d00e607a8e0c8c9d6e0c0e54530bfa4df60bd97f010b54e87e0a8cae460a5033ca0a35e04f098f4acd09380fd408ec05ad086f3aa90800c97f07c612c10796f16d0732605c071f70ce071d588d06c11ca406ad83b905f00a980502310303bc575903aab055031df0d202dd727602c3a51a022551b601645279014b17eb0104198300f0e02400bbfb5a00251dc8
  | 7, 1 => 0x319ed2ae3181d69631478d4f30ed730b300cba072fe0abac2f89bf642f6521192f3605002ea2529b2e93880f2e6248822df7d7e62df4183c2d9f2d212ce3f1ff2c8a7ba42c6d3bcb2bcf2e982bbf38c12b99b67e2a9e8d092a6230c02a60424129cea10f28fc4ff828e7344628b415a328a985ec27e95d0a27d40285279ef905278d47dd278d28f526bde4b62604191425de164a25d0c4c524a7126b244f18fe243717882431c40d24115f1d23e3ed9b23daaaca237931792312db8f22f4070f22ee679722d3b405227deb882189639f2179cdc2217982c72022f7f51cc80a0d1c8dd8af1c61bdca1c5e9a9f1c4c62de1c1b4f211b02b2151a6454051a537281
  | 7, 2 => 0x4ab7752c49dd75b749c95590499c06d4494dc8ea4938351d492891e1491384b748fa3b20486442c548471d1648404e56483bdbeb47f4ffc14766f004469ab1014654d3a6462eb542458baaaf453ce34044f4cd1d444e0fde43c02be1439b689242e055f2428bfec142739699427382b7426c37d54211d02241736a694146a5ea412f3f7f40f0e39e40cb0ceb40c821be3fd77e7f3f710af23e37de0c3de04a3d3da1925e3ce919563ba33fac3b8824803aaf21b3386c03913857c83f3828553738095fd83715035a3676b8463675ac1535dc32e0354f21bd347febe23417a6643410671933c9605833ad43023319f4f832d8cba032b5dfc632a63d7232607e9c
  | 7, 3 => 0x6546fc1964e7d4c564cfb05664cada5264a24fce648300ed643cfea6640d38f063e67dd563a6211462548e1c61cbd3db61a5612861a2575960d46a7c60504ce85fbf91bb5f9847765f8fb3395f317d6a5d8b50955c76bb695bc4c1245bc1c96e5b73dee65ab68dc75a25d2055a04736659c4291c5979f25f59406ff459363f1c58d65031589b4697585e3712577cac46571c0e9656d5135856b5173b560aa85055c65751558416c054357bce5406d17553fa6de35330cfce531b31dc529265b751d2eb3d513a775b50a5cc4b4ffee6004fe6c1914f4120534eaa42c14e04f6154db531944dae138f4cafc42b4bf99b414bd606374ba1a81c4b9545f64b6ef185
  | 7, 4 => 0x80b0623380174aec7fb9bcc77f9eb9e17f7740317ebd748f7e5e47097e0926df7d6f56317d4670c27d0a8db37cdf390b7c674eb07c3da5f07c35fc257b5171497b1fad747a5a6b0a79f6d08479335a00783dceec77858f1b7756b3d0771a35a9763c333675cf857975517b8274788135745cd0817452d75573ed845973b93c3b733a1a7872bce2ca725fcfc371f9328571d98959714b266f713495ac70ff8aad709884206fea429c6fab9d9e6f528c796f4fda6f6e35892f6e295eb96e0fb8e26daae9df6da4a7696cec92016ad0ce026aaa5f386968bee96940b2f668e44eaa68b816ed684d5acb6810395f67c793ff677801c767607f7d66f3f5df660b6b3d
  | 7, 5 => 0x9c1267809b88b4dc9b7a226399e4c5ee99b0aefc99970c36996b00d4996a99eb993a6305990bd25896cc420f9670a7c59659e2859636e312944ae957942d891b93c20839934735ce9334d6a19284e0e99240c04192165aca91c96e0e913362cd9113a2ba911123ba9107ae2d90fb7e4b90f0952e906690159021a2cd901edd428e1c48c58d0a6b948caff73b8c898ace8c5bedf68b285dc48ad0161b8a89fb078a0c929589b9d3908982f6e28973e9a487f4aa5787ef607b87d77bc587d213db87ccba21875bae1686b9e6b8859b058785325e868505c93884f3fb54847892e483e9a44b8355d9d88328b1c483037e5582e27b7e81edab49814a6785813b04bf
  | 7, 6 => 0xb4b03e0ab3e0c9f6b38ec5adb2df2d80b2de4f3db19f7b43b1826e3eb13634e0b11e3baab108c248b09c0f7fb0616476b03607c1b0148cd9af8e6ed3af476e04af011dfcae996afaadb66dccad85d426ad095b1daccd635dacb3c95eaca47bcaac564c50aa806085a9a55355a99fb67fa8bde68ca8aaf6fea884b3c6a815e587a7d0addea7867a8da763db3ba73974cca6c8dad4a6750e55a6659349a658f42ca5ce3948a4e76e44a47dc4b1a44f2b4aa44bf97ba3b15d10a2c519dda28f9fb3a1ff6b67a1d82161a10b87ada0a34c3fa09eff409ff9aa3b9fb6736d9f9f47d79f3943339ef5815a9edade329cee25789cd630d99cc06a8a9c3a568d9c354ce5
  | 7, 7 => 0xcfeebac2cf0cfdf0ced3cd7acec24c3ace8babface6f782fce18d267ce0d0bd6cdf13a2ecd25a85bcc6544b9cb214f4fcaf43ea8caae813bca9acf4bca468591c9eeb97dc9c83e78c974e33ac951df9bc90ee763c8ec387fc8a7995ec84d7868c83e3575c7699c7ac73008bbc6c1d49bc5b10339c56630fac40971b8c406e644c3a53f24c365276bc2dfd697c262b107c1d4f210c07bc497bfdecc60bfb8fc2ebf623801bf2e94b3bedd66b6beaf00e3be0cc146bdb6fc83bda6d551bd727944bcc7e0c4bc7631dbbc4cca00bbe874b5bbc1e3a9b966b376b94fde4eb89a4bd5b851a2f1b7ae08a2b6eddfc0b678c9cab63d5098b5f12616b5f00f32b5498d28
  | 7, 8 => 0xebcdba36ebc7b249eb9e0941eb924926eb75ae00eafa1bbceaeccbb2eab87239ea8b4611ea86bbdde9d2a346e71730dfe6f19e3ce6eb0f6fe680534de619fd63e5fb1fdbe5d3c32de592816be4cb9d88e3c0e331e319adb5e27d6bb2e2114b31e17c136ee16b748fe02ea024e026ff2edfdbe3e1df98c7b3df80a344df57d118def84993dd4a099fdbef145fdb146df8db0b6f7cda1970d4d9db25acd969bdaed90b45acd8a0898ad7e1bf63d74b9fccd6ae3cd8d6aa6eaed633f60ad4902d65d4276c00d3fae11fd3f94fd3d3cd135bd3a4f701d2f4a8c9d2f1e422d2c75125d240b5b8d18917d4d17df489d1203baad1154594d06dac55d02833bad0100f4b
  | 7, 9 => 0xffe2f273ff4df277ff0cf388fe9426d5fe8fcff3fe8794c3fdcdb680fdb2ea1bfd9c6aa0fd68396afd0886c5fc5b162dfc5978d2fb48fb2efaf1e34dfa61d661fa61126af95ca7baf83c6e91f811ea67f7aedcd5f771dbe4f72cb833f6650233f60d2fe9f53ae9b1f494a606f47c8197f3abecc6f3667e36f2ec0243f2a6ec0bf2368209f206da04f1910b3ef180fe26f178a51cf0e04bedf0b53a11f07ed9a2efed1a32ef8f7f33eec41471ee2438ebee221b87edb4ffc6eda1ebd2ed784389ed3cfb38ec61171cec4ec86a
  | 8, 0 => 0x202ec0801f30158c1d3206d31cf51ab41c429a3b1b7a5e6c1afe2ed51a69146e19cec22119adf713191da0511895a0001795e89716d17ef21526407d14e4c6381430f74d13d5d671137f559c13741cbf12afea6011f56dd811a74fbc119d6b9d10cf47f70fe08cab0fd78a7a0f3fa5900f0eb80d0ebc67fb0dcb36fc0d3268a60bec28f30b0609310ab35a530a944c7d0a7c280e0a7b81a90a6e173a0a39349c0a332f5109c00ece08f35af2089092cb07c4f17b074f616d071d588d07116f42069910f80674480d06313f6306154010056d361b04dcbd2404d9263804802b8e0442b31802c61e3b02aad2c5029f3d0301dbcf0801b0745000ddf2a30028e6e6
  | 8, 1 => 0x416b83fa41270551404bf199404419283e70b6583dcb64ed3d4653de3c5a87423bbd06593a54d7ca394fb8b438b5980337af9cee379bce513758d8c136b8da2f3665029135d682b2351f28e73517af4534a4d2713415ef4933c8c07d3380ffa73320e7c332c1978b321af59831a9088330f8a7682ee480802ecb0af82e8161812e4d59812de6aff22dc2dfc42d85324f2b1fd4852adb030f2a709c152a4383fa2a134ad929cf964b29c1469029961c03292cd5a028d33cda28c93b4a27b71d74279ef9052770017726f7bebc2651bd62264ef7d725ad0e8c254a64ef249b1c8a24582c842406283b2337f35b224ab559224177ba21cfeb6a20e0c9552073dbac
  | 8, 2 => 0x61c4ca09611f4c9560de9ed75f8fb3395ee1b02f5ec4e5225e76f40d5e46c38d5df314645dce195b5cf92bd15c99a7b05c09abb45b642e405b104e755a3189ca59062bc158f33c3358afec955843cc1457420ab357071c3856cab36256167e7d55ca6f1f5497707f53af9a6d53a138d552f4ce4052d7e4e852c743405288adbf51e8ca4851d22d555146eedb50eb91744fd860234f3dc68f4ea4dd984c197ce34beff0934b8bd0864982a83a49749549493fdda948c49ed047aa8650479eb2bf4747e7a84732c7a14729fcca46b8ecfa467d24f3460f732745719815451c491b44a1f912440a4d6e4291700b42890576426ce242422334834221001141bedf38
  | 8, 3 => 0x82b4986e826e7464815d8ac980f8674380bf2f2980b4a4e980761e007fd0a08c7f1c12af7f07cb617eb7bd647eb1fcf27e439ce07d502ff17cacc4a47c35fc257ba151157b6994847b34b1e67b0689127b0410d47a7d515179eed83c79bd286f789c2ad6781bbe8877b1e1af7703944876f5200b75f5267075ae762f757993917451b6ed7433b9e773f5bfea73ed845973d65445739aba4d72f0848b7124643070c409cc709f29e06ff842d26def1a866ddf9bf86c9dac1a6c7230226c3fb0cc6c2af9786ba28d866b7a3fad6b6945db6aad1ab56990f25069033c0067684a7d66849277661d9a4d661ad9ab65348fde63be5309636c4ec0632cf89861f941b8
  | 8, 4 => 0xa9167427a8249728a7b45779a7325707a6132c8fa5eab8fca42edecaa3dcda81a3bc95ada390573ea1f93924a0c71ed7a0580e3a9fdffdca9fcaa3459f83e89d9f7083209d88b8ae9d5b548d9d4346a79cc887c49cbba7049c702a6a9c2db8489bda8e5b9b6fd2399aca54c59a1ae87b99e605dd9980045f98a02c339856c76d98431062975f761496c8988295af21c395a5e402956f33f7943c37c093ed392e925af4c5924c0e4491eed44490bdf7528f7e85b78ed83cbc8d8d8c8c8d7d2b808cf5db518bfe1f158bf9ac1f8af1f70b8af104c38abc432d891d8b7388e8cebf878f7c00873abcfc869920c3863e8dca84ea278a84833e2e8404f51383a44de0
  | 8, 5 => 0xd2cb8086d29025d1d25f6005d170931fd134612bcb9ed109cb6282cccb4cccc0cb241fcaca247a61c9eeb97dc9595a80c8056c20c749d4ecc6c7a70fc6ac745fc6a0e381c5abd254c5a4b44fc4fea445c4c3a943c4339b28c3cac511c35c2706c31a71ffc25b793ec24a4dcbc23db30dc1c7c6d9c1a17268c05ae385c0327cabbe9151c1bceb6dddbbe65413ba7e2584ba6a3759b9c254c7b9344ae2b917cd8fb8a6039ab88c4a49b7f3667ab7df36a2b6e81122b5416367b4dfba16b399e06cb2eae545b2c83eebb1935d20b0e519a9afb0ccd5aedf1bd4ae6d5906ad45c27daccbe886ac0707d9ac040c56ab5143c1aacf6c60aaab0016aaaa1b96a995736e
  | 8, 6 => 0xf55045d7f40a6c2df3f7ad9df3481209f2f071d0f2d80fa1f2d2750bf2b86089f2721ab8f2510bcaf19e7e90f11ca230f0c94cbff09436ceef602a22ef463ff4edb64e3eed4cb68ced407379ec02065ceb3ff821eada512ae93f53c7e8a00d74e7b46f4be7a23e5ee7919837e7484ecae71fe221e6dbec66e682d354e65b44bde646e807e60659a2e5439b84e458ac4ee15f5fa9e0b4e719e0ad28e6dffc3c88dfbe34bfdf7e4a35deea97d0dd2676c2dcc17b12dbe05dfadb9cc1d4db3ae086db1011a3d92f797bd83ae811d76b586dd7575791d744e4e4d70629ebd64c5e49d5c491f4d5a17579d57b2f68d56e1b5dd46d5c29d3c176aed3803890d2cc32a8
  | 8, 7 => 0xfcfd74c7fc959272fbd7cab9fbb7c077fb4c7a98fb443382faea3f8cfadac31afad91c3efa3b72c5f9e44c09f9cf5244f5b77c00f5852875
  | 9, 0 => 0xf98822def7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c2f82f95be137c31b398956eb2f317faaa83b7faaa179779a31aba40a11191f4904481bd8c28a32f85e9baae7be7163e7b9511f55c4f4d0e586cdc5d4d8b8bdc4bb8176e3f2081f13dd5d1c130be63352efa42271bc284e219d9378513753dcd120d0f3e0ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff0000f0f00000f0f00000eeeeeeeecccccccceeeeeeeeccccccccfffffff0ffff0000fff0fff0f0f00000ccccccccccccccccccccccccccccccccaaaaaaaaaaa0aaa0aaaaaaaaaaa0aaa0fffffff0fff0fff0fff0fff0fff0fff0cccccccccccc0000ccccccccc0c00000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 1 => 0xffffff00ff00ff00fff0ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffff88888888ffffffff88888888eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeefff0fff0fff0fff0fff0fff0fff0fff0ffff0000cccc0000f0f00000c0c00000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaafff0fff0aaa0aaa0fff0fff0aaa0aaa0
  | 0, 2 => 0xfffafffa00000000fffafffa00000000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0ffffcccc00000000fcfccccc00000000cccc0000cccc0000c0c00000c0c00000fffffffffff00000fffffffff0f00000fffffff0fffffff0fff0fff0fff0fff0ffff000000000000f0f0000000000000aaaaaaaa00000000aaaaaaaa00000000
  | 0, 3 => 0xfffffffffff0fff0fffffffffff0fff0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0ff00ff00ff00ff00ff00ff00ff00ff00ffffffffaaaaaaaaffffffffaaaaaaaaffff0000ffff0000ffff0000ffff0000ffffffffccccccccf0f0f0f0c0c0c0c0ffffffffccccccccffffffffccccccccffffffffffff0000fffffffff0f00000
  | 0, 4 => 0xfffafffafffafffafffafffafffafffaffffaaa0ffffaaa0faf0aaa0faf0aaa0ffffffff00000000ffffffff00000000eeeeeeee00000000eeeeeeee00000000fff0fff000000000fff0fff000000000ffff0000cccc0000ffff0000cccc0000cccccccc00000000cccccccc00000000fffffffffffffffff0f0f0f0f0f0f0f0
  | 0, 5 => 0xffffffff00000000f0f0f0f000000000ccccccccccccccccccccccccc0c0c0c05555555555555555555555555555555500000000ffffffff00000000ffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffffffffffff0000000000000000ffffaaa0ffffaaa0f0f0a0a0f0f0a0a0fffffff000000000fffffff000000000
  | 0, 6 => 0xfffcfff0fffcfff0fff0fff0fff0fff0eeeeaaaaeeeeaaaaeaeaaaaaeaeaaaaaffffaaaaffffaaaafafaaaaafafaaaaaaaaa0000aaaa0000a0a00000a0a00000fffffff000000000fff0fff000000000fff00000fff00000f0f00000f0f0000033333333333333333333333333333333cccccccccccc0000cccccccccccc0000
  | 0, 7 => 0xfffff0f0fffff0f0f0f0f0f0f0f0f0f00000ffff3333ffff0000ffff3333ffff0000ffff0000ffff0f0fffff0f0fffffffffcccc00000000ffffcccc00000000cccc0000cccc0000cccc0000cccc0000ffffffff00000000cccccccc00000000000f000f000f000f000f000f000f000feee0eee0eee0eee0eee0eee0eee0eee0
  | 0, 8 => 0xffffffffcccc0000ffffffffc0c00000fffff0f0f0f0f0f0fffff0f0f0f0f0f0fefe0000fefe0000f0f00000f0f00000ccccccccccccccccc0c0c0c0c0c0c0c0ffffffff00000000fcfcfcfc00000000eeeceeeceeeceeeceeeceeeceeeceeecfffffff0ffff0000f0f0f0f0f0f00000fffffffff0f0f0f0fffffffff0f0f0f0
  | 0, 9 => 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ffff0000ffff0000c0c00000c0c00000ffffccccffffccccfcfcccccfcfcccccffff0000f0f00000ffff0000f0f00000ffffffffaaa0aaa0ffffffffaaa0aaa011111111555555551111111155555555ffff000000000000ffff000000000000ffff0000ffff00000000000000000000
  | 0, 10 => 0xaaaaaaa0aaaaaaa0aaa0aaa0aaa0aaa088888888888888888888888888888888aaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa0eeee0000eeee0000e0e00000e0e00000ccccccc0ccccccc0ccccccc0ccccccc0ccccccc0ccccccc0ccc0ccc0ccc0ccc0ffff0000fcfc0000f0f00000f0f00000fffcfffcfffcfffcfffcfffcfffcfffc
  | 0, 11 => 0xfffffffffcfcfcfcf0f0f0f0f0f0f0f0ffffffffffffffffcccccccccccccccc333333333333ffff333333333333fffffffffffffffffffffffffffff0f0f0f000000000000000000f0f0f0f0f0f0f0ffffffffffffffffffafafafafafafafaeeeecccc00000000eeeecccc00000000fffffff0ffff0000fffffff0ffff0000
  | 0, 12 => 0xffffaaaaffffaaaaffffaaaaffffaaaafffffcfcfffffcfcf0f0f0f0f0f0f0f03333cccc3333cccc3333cccc3333cccc00000000000000000f0f00000f0f0000ffff0000ffff0000ffff0f0fffff0f0f0000ffff0000ffff0000f0f00000f0f0ffffccccffffcccc0000000000000000cccccccc88888888cccccccc88888888
  | 0, 13 => 0xffffaaa0ffffaaa0ffffaaa0ffffaaa0fffffffffffffffffcfcfcfcfcfcfcfceeee0000eeee0000eeee0000eeee0000ffffffffffff0000ffffffffffff000000000000333333330000000033333333ffffaaaaffffaaaaf0f0a0a0f0f0a0a0ffff0000ffff00000000ffff0000ffff11111111111111111111111111111111
  | 0, 14 => 0xffffffffffffffff0000ffff0000ffff0000ffff0000ffff00000000777777770000000077777777fff00000fff00000fff00000fff00000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0fffff0f0fcfcf0f0f0f0f0f0f0f0f0f0ffffffffffff0000f0f0f0f0f0f00000fffffafafffffafaf0f0f0f0f0f0f0f0
  | 0, 15 => 0xfcfc0000fcfc0000fcfc0000fcfc0000aaaa0000aaaa0000aaaa0000aaaa0000fffffff0fffffff0fffffff0fffffff0fff0fff0fff0fff00000000000000000aaaaaaaa55555555aaaaaaaa55555555ffff0000ffff0000fafa0000fafa0000fffff0f0fffff0f00000000000000000fffffffffffffffff0f0fffff0f0ffff
  | 1, 0 => 0xffff00000000ffffffff00000000fffffefefefefefefefef0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0cccc3333cccc3333cccc3333cccc3333fffffffffffffffffffff0f0fffff0f0ffffccccffffccccf0f0c0c0f0f0c0c0ffffffffffffffffffffffff000000003333ffff3333ffff3333ffff3333ffff
  | 1, 1 => 0xffff0000ffff0000fcfc0000fcfc0000eeeeeeee88888888eeeeeeee88888888fcfcf0f0fcfcf0f0f0f0f0f0f0f0f0f0cccccccccccccccc3333333333333333ffccff00ffccff00ffc0ff00ffc0ff00ffffccccffffccccffffccccffffccccffff0000ffff0000cccc0000cccc0000ffffffffffffffffaaaaaaaaaaaaaaaa
  | 1, 2 => 0xf0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f000000000555555550000000055555555ffffffffffffffffffff0000ffff0000cccccccc33333333cccccccc33333333eeeeeeeeeeeeeeeee0e0e0e0e0e0e0e099999999999999999999999999999999ffff0000ffff0000ffff0000f0f00000
  | 1, 3 => 0xfffffff0fffffff0f0f0f0f0f0f0f0f0ffffffffcccc0000ffffffffcccc000000003333ffffffff00003333ffffffff11111111333333331111111133333333ffffffff000000000000000000000000fafa0000fafa0000fafa0000fafa0000cccccccccccc8888cccccccccccc8888aaaaaaaaaaaaaaaa0000000000000000
  | 1, 4 => 0xeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaffffffffffff00000000000000000000cccccccccccccccc0000000000000000aaaa5555aaaa5555aaaa5555aaaa555500000f0f00000f0f0f0f0f0f0f0f0f0ffffff0f000000000fffff0f000000000eeee0000cccc0000eeee0000cccc0000fffffffffffff0f0f0f0f0f0f0f0f0f0
  | 1, 5 => 0x22222222222222222222222222222222cccccccccccccccccccc0000cccc0000ffffffffffffffff000000000000fffffafaf0f0fafaf0f0fafaf0f0fafaf0f0f0f0f0f0f0f0f0f0ffffffffffffffff0000ffff0000cccc0000ffff0000cccc333333333333000033333333333300000000000000000000ffff0000ffff0000
  | 1, 6 => 0xffffffffffffffff0000ffff0000fffffafafafafafafafafafafafafafafafaffffffffffffffff0000cccc0000cccc000000000000ffff000000000000ffffccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000ccccbbbbbbbb33333333bbbbbbbb33333333bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb
  | 1, 7 => 0xffffffffcccccccc0000000000000000ffffffff11111111ffffffff11111111f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3ffffccccffffccccccccccccccccccccffffaaaaffffaaaa0000000000000000aaaaffffaaaaffffaaaaffffaaaaffff1111ffff1111ffff1111ffff1111ffff00000000ffffffff00000000cccccccc
  | 1, 8 => 0xccccccccccccc0c0ccccccccccccc0c0cccceeeecccceeeecccceeeecccceeeef1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f10000ffff0000ffffffffffffffffffff00005555000055550000555500005555ffffffffffffaaaaffffffffffffaaaaeeee0000eeee00000000000000000000ffffffffffffffff1111111111111111
  | 1, 9 => 0xffff1111ffff1111ffff1111ffff1111ffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000ffffffffffffffffaaa0aaa0aaa0aaa0cccc8888cccc8888cccc8888cccc8888fafafafafafafafaf0f0f0f0f0f0f0f0ffffffffffffffffcccc0000cccc0000ffff0000cccc0000cccc0000cccc0000
  | 1, 10 => 0xeeeecccceeeecccceeeecccceeeeccccffff0000ffff0000ffff0000cccc0000ccccccccccccccccccc0ccc0ccc0ccc000000000ffffcccc00000000ffffccccffff0000ffff0000fff00000fff00000eeeeeeeeeeeeeeee00000000000000000000ffff0000ffff3333ffff3333ffff00003333000033330000333300003333
  | 1, 11 => 0xffffccccccccccccffffccccccccccccff11ff11ff11ff11ff11ff11ff11ff11ffff0000eeee0000ffff0000eeee0000ffff3333ffff3333ffff3333ffff333333330000333300003333000033330000fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0000000000000000033333333333333330000000000000000ffffaaaaffffaaaa
  | 1, 12 => 0xff00ff00ff55ff55ff00ff00ff55ff55ffffffffffffffff0000aaaa0000aaaafffff0f0fffff0f0fffff0f0fffff0f0c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8ffff0000ffff3333ffff0000ffff3333ffffffff33333333ffffffff33333333333333330000000033333333000000000000000000000000ffffccccffffcccc
  | 1, 13 => 0xfafafafaf0f0f0f0fafafafaf0f0f0f0fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f00000000000000000ffffffffccccccccffff0000ffff0000eeee0000eeee0000ffffffffffffffff0000000033333333ffff0000fcfc0000ffff0000fcfc0000ffff0000ffff0000ffff3333ffff3333ffff3333ffff33330000000000000000
  | 1, 14 => 0xffffffff0000aaaaffffffff0000aaaafcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc0000eeee0000eeee0000eeee0000eeeef8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f0f0fffff0f0fffff0f0fffff0f0ffffccccccccc0c0c0c0ccccccccc0c0c0c0000000000f0f0f0f000000000f0f0f0fffff0000cccc00000000000000000000
  | 1, 15 => 0xfffffffffffffffffff0fff000000000ffffffffffffffff0000ffff00000000aaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa00e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0efefe0000fefe0000fefe0000fefe0000fffffffffffffffffff0fff0fff0fff00000aaaa0000aaaa0000aaaa0000aaaaeeee0000eeee0000cccc0000cccc0000
  | 2, 0 => 0xffff0000ffffffffffff00003333ffffffff00003333fffffff0fffffff0000000000000000005050505050505050505050505050505ccccccccccccffffccccccccccccffffffffffffffffffff0000555500005555fffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffff00000f0f00000f0f
  | 2, 1 => 0xffffffffffffffff0000333300003333f0f00000f0f00000ffff0000ffff00000000000000000000eeeeeeeeeeeeeeee0000ffff0000ffff0000cccc0000ccccffffffff00000000fff0fff000000000ffffffff00000000ffffffff33333333cccccccccccccccccccccccccccc000000000000eeeeeeee00000000eeeeeeee
  | 2, 2 => 0xfffffffffafafafafffffffffafafafaf0f0f0f0f0f0f0f0fffff0f0fffff0f00000ffff0000ffff00000000000000000000000000000000fffff0f0fffff0f0ffffffffffffffff333333333333333333333333333333330000000000000000ffffccccffff0000ffffccccffff00000000000000000000ffffffffffff0000
  | 2, 3 => 0xffffffffffffffffffffaaaaffffaaaa00000000aaaaaaaa00000000aaaaaaaaffffffffffffffffeeeeeeeeeeeeeeeeffffffffccccccccccccccccccccccccffffffffeeeeeeeeffffffffeeeeeeee0000000000000000cccccccccccccccc00000000cccccccc00000000ccccccccccccc0c0ccccc0c0ccccc0c0ccccc0c0
  | 2, 4 => 0xffffffffffffccccffffffffffffcccc03030303030303030303030303030303ffffaaaaaaaaaaaaffffaaaaaaaaaaaafefefefefefefefefefefefefefefefeffffccccffffccccffff0000ffff000000000000ffff000000000000ffff000000000f0f00000f0f00000f0f00000f0f44444444444444444444444444444444
  | 2, 5 => 0xffff8888ffff8888ffff8888ffff8888ffffaaaaffffaaaaffff0000ffff0000ffffaaaaffff0000ffffaaaaffff0000ffff0000aaaa0000ffff0000aaaa0000fffffafafffffafafffffafafffffafaffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffccccfffffcfcfffffcfcfffffcfcfffffcfc
  | 2, 6 => 0x55555555000000005555555500000000fffffffffffff0f0fffffffffffff0f0eeeeeeeeeeeeeeeeccccccccccccccccfffffffffcfcfcfcfffffffffcfcfcfcffffffffffff0000ffff0000ffff0000ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeee55550000555500005555000055550000
  | 2, 7 => 0xffffffffffffffffffffffffccccccccffffffffaaaa0000ffffffffaaaa0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x58281260803818c0a0401980802003
  | 4, 0, 0 => 0x5828420040d820400640f814080040e878020040e838140940e02c0e0640d82c340940c82c0e0940c008080040b81c081640585428004098480800405844020040401c0810407838020040682c0e0c4
  | 4, 0, 1 => 0x1181c080341102c40094
  | 5, 0, 0 => 0xd82c5e2e00282c0e04168b14441d048ac54a1c0e8380e0650d8741c1a04a89416070200144a0b1481000a250581c120451402c0e040028643a0e0382544a27038102ca250589808005058540e04002894040702001416071201000a1d0a83828005
  | 5, 0, 1 => 0xe838142100289416070200d4360b0d08400a250581c0c0051282c0e360228941635020d1416330381000a25090c8080050c86c162004a82c0e00188b143617100102ca250581c600050c82c0e210028603a1e0200144a0b0501000a170581c08005
  | 5, 0, 2 => 0x110741c091529003a3f1800143a0e048f854a250380062395068741c070628f016070200141604000f458a0d0581c080051e02c403b00282c0e041d00144a07020b472a220e8801c0951281c70040028946e070200144a0b0281000a1c0d82c40065
  | 5, 0, 3 => 0xe838220100290016300012148e0b0381000a1b040380c2a523074403000288816201080143e230381000a1c0581c081050c02c22040028941645020014360b1d11000a1807838080050590c0e0400289416072100144a080381000a250590408005
  | 5, 0, 4 => 0x2302c600015284c16070200144a0b0213800a2505934280050d82040040829301630000a94960b0381000a25020007a3950686c16200628941607168c544a0b020007aa2205838122a50d82c86440028883a0e250a9436231001006a490588060005
  | 5, 0, 5 => 0x4a0b03810aea250581c185650381000391628941600188f544a0b03810aaa2505950080051282c0e2e00289416072980144a0b020b47aa250581c020051282c0e5200289416510200144a0b1f8c000a252801c9e005
  | 6, 0, 0 => 0x1282c7e041d8018b8250581c08006129303a3f020018381d0701c081060c0741c110200184a1b0588008036128741c45020018361d070e8880061282c4007020b584a0b03844080061286c08002d8e584a0b2d01c080061286c16200300183a0e2c8ec002a61296016200200183e250581c08006
  | 6, 0, 1 => 0x1286c4004168e58381b058380c2a61286c4038020018921d10038600061282c0e04000b58801d070c0004861e0741c3b0018588e1d0701c08006110741c60000a984a1b0597c080061286c165e220018921d07000ba2a62006c1004000a984a1b038100039611074400e10801838220e838182a6
  | 6, 0, 2 => 0x128741c00328a98780b070ec002a60686c3a20070318781b0588008006128741c07168c581a1b05880080060e83842001f0a984a0b038105a2a61286c16040019184a1d07010003d61298c16040016d84a0b1781c080060d82c40041d0018361d21838880061282c4007000c584a0b1001000626
  | 6, 0, 3 => 0xd8741c09358a98441d07090002a61286c166a0200184a1d07010006961282c0e00188a98360b21880080061286c16202100184a1b04080080060686c3a0e340a984a1d07000ba4861299c163f0200184a0b1181c080061286c1666020018002503810003951286c4000188e584a4c0581000486
  | 6, 0, 4 => 0x686c3a0c398a98381b0588008106128883a720200184a1b059c4080061286c16700200183a0e120ec004861286c1607020b58781d070ec5a2a6260741c30000a984a6f05880080061282cdc070200181a1d07030da2a63609416070200184a0b0381000106110741c09000a984a1b058105a5b6
  | 6, 0, 5 => 0x1286c1607000c584a0b10010003d6230741c30000a984a0b3c010007661102c1c21000a98ee250581c080060588008003b0b184a120581c080061286c16001896d84a0b2681c080062e06c162f020018361d07030ea2a61282ce8070200184a1d070109c006128749a0e0a00183e1b1188008006
  | 6, 0, 6 => 0x1286c166e22001800250581c082d51286c1620168c584a1d070105a3d6128741c070080184a0b03810007c60d88c1c04018a98361d07010f62a61282c0e042200184a0b3d08008006128741c510200184a0b1f81000766128747e0e180018920b070c0002a6128741c30001e5830250581c08006
  | 6, 0, 7 => 0x1282c0e04000d18921d070c05a2a61282c08001e8a98ee3c0e83876006128741c5402001902250581c08006128741c071700184a0b03810760060686c160e060a98961b05880080061e0741c00400a984a1d3f8fc08006110741c21168a9836220e838122a61282c0e04001f984a7d0581c08006
  | 6, 0, 8 => 0x361003a3f0200184a0b0383008006129183a070200183a150701c080060c86c3a09158a983a0e03890080061282c1c30001218360b1f810002c6128741c84000a984a830581c080061286c16820200184a1d0701c185661282cf404000a9800250581c003151282c0e040015984a1d07000623d6
  | 6, 0, 9 => 0x128741c301692184a1b05810003d61286ca0202780184a2002000727661282c0e04000c590e1d07010002a61299c16070200184a1d0701c120461286c16860200184a0b03810003d61282c0e0400215832250581c080060d8201c04080a984a490581c08006000883a0e048a94321d07024ec2a6
  | 6, 0, 10 => 0x2006c1609020a98d84905880080061286c16202980184a0b0381028006361001604001218381d07018ec2a612a2816070200184a1d0701c08006110741c09020a98162003810002c6361183a20020018381b0e818562a61282c6a070200184a8a05880760061282c40044480184a0b0381110006
  | 6, 0, 11 => 0x1282c0e320200184a1b05880185660d88008001c8b18781d1d800562a6128741c0a020018002505810003d51282c08002d9d984a270581c08006129f4e8200200184a1b05880085560d8741c2f1700183a0e038105a2c6128743c070200184a1b059e0080061286c161a0200184a1b058805c006
  | 6, 0, 12 => 0x1286c162e000a984a0b03810420061286c4e20020598361d070311c2a6128751a070200183a0e03800622c61282c0e04000b184a1b1f810003961286c165a0221584a0b0381000766128741c07180018160702000582a60c8741c07108018360b10090080061286c3a0e0023184a8b0701c08006
  | 6, 0, 13 => 0x128741c071b0118801b058c0002a612a5016070200184a1d1a838083460d82c08002d8b18d84c05810002a60d8741c93000a984a1b05880120461286c16920200184a1b0e839222a61282c4004169d984a9005880080061406c16200200184a0b47880080060c86c3a20070258781d070ec00486
  | 6, 0, 14 => 0x248746000158a98381b0e8801c0661282d34040012184a1d072640048612a401604000a98360b03810002c61282c0e040026184a0b1000062766110744200158a984a0b101b4080060d8741c1a1080184a1d4b81000486128752c070200184a1d0701c0c0060d8741c064a8a984a500581c08006
  | 6, 0, 15 => 0x1282c0e040005983a0e03810740064f06c3a0e048a9832220e838122a6128881620020018805805810002a636094163f0200184a6705880087e60e83876004e8a98361705880080060d82c4004168b184a0b0381000396361181604000a98381b0e839382a6128800e04000e584a0b03810009b6
  | 6, 1, 0 => 0xd85c1c040b0a984a0702000722a61e0741c07020018000b03810002c51282ce83f020018360b10000622c61286c169f0200183a0e020007a2c6068741c070200181a1d07030ec2a61282c0e5e0200184a1b05880600061e074400e1d8018321b05880420061286c163f020b581a1b0e830562a6
  | 6, 1, 1 => 0x1282c0e040029584a1d07011482a60e09416070200184a0f0701c080060e90c1c070200184a0b038109e0061286c16040028d84a1b058fc003160c86c160e048a99441d070c0002a60e0741c06508a984a1d18000564861298c16200200184a1b05a80080060c86c3a0e250a984a0b03810005b6
  | 7, 0, 0 => 0x94360b0381000c250e8394e0400121c4a1b0e83808001eb8943a0e03810003171299c3a0e0381000e250d82d3404000a9c003c0e8387600153094361d07264002a7128741c04001d94ce250d8750c0e02001c4a1b0e8105a2b24386c3a0e1d000622a7128741c09021d854e250e8380e04000f5cee250d83808001cb9dc4a1b0588008007
  | 7, 0, 1 => 0x558943a0e02000ece1b110741c21000a9c4a1d0701000aa1538943a0e03811100070e06c3a0e0301054e250e800622b3b0a9c4a1b0e83800a915386c3a0e06158582a71e06c3a0e000c454e0d1286c3a0e060a9c4a1d36810002b153895280b07010004870686c3a0e000c454e0b070100076160a9c4a1d070105a7624389436a80e83808007
  | 7, 0, 2 => 0x1286c3a00188ac90e250d8741cb0578a9c3a200701c0800163894360b10010007e7129f4360b1001000e250e83808ae00121c80250d8747e04003894361d0701000ad700094360b100105ac1b05838080016121c4a1d1a8380e04003895141d100387600712874400e0222400e250d82c4004001f1c4a1b05ab00800153894360b1001088007
  | 7, 0, 3 => 0x1286c3a20070b800e250d82c40041d801c4a1d070006276243900361d07024082a71299c3a043f0ac54e250d82c1c2d188a9cd8490e8801c040038943a7302000ec2a7128741c070205000e6c200741c0400121c4a1d071b4080024386c3a04168ac582a7128741cb3002c854e25450741c0702001c4a1b0e839620015386c921d070c0002a7
  | 7, 0, 4 => 0xc86c3a21000ac54e250d82c400400159c4a1d07010005b3b3894360b5b0105a2a71286c3a730200090e4b0d82c1c04000a9c4a1b0e810002b30b894361d3c038080071e0741c041d80054e250e83808003b2d5c4a220e810002b1538943a0e02001684870e838082d3b0b054e1b0e83818242b0a9d02250d82c4004003894361d0706808007
  | 7, 0, 5 => 0x1286c163f0200090e250e810760015921c381b0e8382031153a04361d07000629b7128741c04001d8c2e1b0e838082d16121c4a1b0e8c0002b1538943a0e02001722a71286c16042200054e250d874400e06159c361d0701000b815380000250581c080053b8943a04000acece001286c1620000c5800250e83808001eb06c3a0e020016e2c7
  | 7, 0, 6 => 0x1282c1c04002dcece1d071b40800160a9c4a220e83808002438741c0702000582a71286c16bd0200054e250e839783b00121c4a1d070c0007615386c3a2007090080071286c3a04000ad76e00110741c21000a98361d000c4562c1538943a0e022e8004870c8741c21001d854e401282c08003b0a9c4a830d82c40040038943a0e02224002a7
  | 7, 0, 7 => 0x20094360b0200090e250e8380e0410801c00490e8386000153094441d0701000bf71286c160e0222130e250e8380e04000b1c4a1d0701000765db89436a8058380800712a503a0e000c490e1d070006276160a9d7c1b0e8380800153894361d2d038088571286c3a0e2b1a054e250d82c400c02001c4a460d87440040038943a0e0381000767
  | 7, 0, 8 => 0x128741c0c3695854e250e8801c04169d9c4a1b05880080042b86c3a7302000582a712a403a200701000e191286c162002001c4a1d07010fcc3153894361d070c0004871286c16b6000c454ec2128741c0400121c4a1d478801c040038943a0e3681000c171286c920b1001000e771286c160e020b5c4a1b0e8380800603894361d070b8002a7
  | 7, 0, 9 => 0xd8741c040016c58e250e8398c003b0a9c441d07010002c153894361d62810002a7128741c04448014ae6c260741c04000a9c3a0e121b40800153894361d03000562a7338741c043f0b054e250d82c4004000c5c4a670d82c4004003895141d070ec006171286c3a200702408e250d8741c9202001c361d07000622c243b104a1b0583808007
  | 7, 0, 10 => 0x128741c046400054e250d9401c4f000a9c4a0e0200072761539dc4a1b05838003171282c4004001d854e250daa03a0e020b5c4a1b0e8398e001538943a0e03000ec2a72006c3a0e1800054e770d8740800158b1c4a1b058800888003895281d0701c08007110741c041080054e250d87418732b0a9c4a1d070105ab73b38001a1b0e838182a6
  | 7, 0, 11 => 0x248741c041800054ece0e8380800668a9c4a1b0583808006638943a200700062767361243a0e1800054e2533874080015921c4a1b0583808005fb86c3a0e18000582a7128741c046580090e250d82d9404000a9cee1d07010007616386c3a2439810002a72006c16041080054e250e83808c900121c4a1d10038da04003900360b02000582a7
  | 7, 0, 12 => 0x128741c070200136e00128741c300012184a1d4d0380800243895140b070ec002a71282c1c044480054e250d83808001c921c4a1b058800800243895201d07010002a73b894360b5b01000e254506c162002001c4a1d070ec00d01538741c041d80058487128751e0e0200054e25678741c04000a9c361d0701c08001638943a0e0381000987
  | 7, 0, 13 => 0x128741c04001d9a4e2533874400e021f9c4a1b05838a600153894361d0722062987128741cd71d80054e250daa03a0e000c5c4ad60e8380800153894360b0717800a570d874400e020b458e250d82c1cd5000a9c361d0701000d41539b08c1d07010002a7128741c0018adcece2505b4c1c04000a9c4a1b0e810002b6938943a0e02001a22a7
  | 7, 0, 14 => 0xe838083a001d854ec41286c3a0e000c5c4a1d071b40800153894360b07010aa2a71286c3a0e0017454e250d82db404000a9c4a220e8801c04003894361d07001b2a5712b60361d0701000e0d0d8741c0c020a9cee250d8741c2d18b86c3a041d000562a7360943a3f0701000e250d9301604000a9cd84905838080015389436270588008007
  | 7, 0, 15 => 0x12874da730200054e25450741c3b168a9c4a1d07011122d153894360b10010007671286c160e0615854e250e838080061921c360e02000722c153894361d100386000712b703a0e0036c54e1b058800800160a9c321b0e8801c21003894361d1f838082d71e06c3a04000ac54e190e06c3a0e060a9c4a7d3a0380800153834361d02000562a7
  | 7, 1, 0 => 0x128741ca10200054e670e838080016121c4a1b0e838600053386c160e12010002a7128741c041800090e250d82c400410801cd8250e838600024389436de07010002a7000741c070200058c1b0e8801c00188b1c4add0e8380800153894360b10010002c70c86c3a0e3000054e3c0e83808003b0a9c4a1d0701cbc040038343a0e02000ec2a7
  | 7, 1, 1 => 0x620943a0e020ec00e250e839783b000a9c4a1d020005676243894361d07000627971286c4e0e0205854e2531874400e02001c4a1b0ea801c040038943a0e020007c2a71286c3a0e000c57ee250d8741c0c300a9c4a1b058fc08001538943a0e03810005b70d8741c241d80054e250d8741c04002d5cd8490e838082d1538948c1b05810002a7
  | 7, 1, 2 => 0x1286c160e0481054e254a06c162002001dc41b0e83800e11539b04a0b07010004871286c3a0e0212854e2505838082d3b0a9c4a1d0722400311538943a0e0381000a5712b80361d0701000e1c128741c0702001c3a0e020e912001538a0360b07010002a71286c3a0e0200146e250d8747e0e000c5c4a220e8380800153895be1d070ec002a7
  | 7, 1, 3 => 0x361243a0e000c454e250d8741c004e0a9c361d07090082d153894361d07024762a70e06c3a04080ac54e810d874080015a6dc4a1b0583808005bb8943a5a0701c080071286c3a961001000e250d874400e03001d143c0e8387600153894360b0701000a6712b8c3a0e0200054e250d940162002001c4a1b0e8386000153894360b5e800622a7
  | 7, 1, 4 => 0x1282ce80e0200090e1d020005676160a9c38220e83808001538943a0e020ec007970e0741c04081d854e250db9c1c04000a9c80250d8100039153a043a0e02000ec9b712874400e038105ae250d82c400400261c4a1d070100076733895ca1d070c0002a71286c16047200054e001282c4004001d984a1d0701c2204003894360b070105a487
  | 7, 1, 5 => 0x360943a0e020b490e250d82c4004000e5c4a1b0e97c1c04003900381b05810002a712a283a0e0020054e190d8741c09000a9c4a1b0e838bc44003864441d07084002a71282c1c00189d854e250d82c40040026dc4a1b0e8380031743894c61d07010002a7128747e0e020ec00e254a074080015921c4a0b071b408001539704a1d0701c08007
  | 7, 1, 6 => 0x1286c160e000c490e250d8741c0416addc4a1d073b0080015389416b602000ec2a70d8741c24000c454e250d8741c04003adc4a0b1001c0800153895d41d07010002a73b895141d070ec00e1b0e810002b16121d56250d87408002db9dc4a1d070111200712ba43a0e0200054e250e8380e04000b5d3c490e8380800153a78361d07084002a7
  | 7, 1, 7 => 0x128741c07020b454e250d82dde04000a9c4a1b0e8380800323894c61d07010005b71286c16ee0200054e250e8385e0702001c4a1b0588008000b386c3a2007010740071286c3a2d188ac54e253382c1c043f0a9c3a0e02000ec2c2438943a200701c003170d85c160e0200054e1b05838082d160a9dda250d8741c040038943a200701000627
  | 7, 1, 8 => 0x1286c4004000e454e2505bcc08003b0a9c781b0e8801c040039b04a1d07000624870006c16200200058c250d82c1c0400185c1a1b0e8801c04003894360b023c8002a7128741c065080054e250e8385a313b0a9c4a1b05880bc04003894360b02001e22a7128883a0e02001e0e250e838da04168a9c4a1b05ad80800243894440b07010002a7
  | 7, 1, 9 => 0x128741c04002c890e250d874cc0e02001c4a0b070107600243894360b10010005b71286c3a73020b454e25260741c0400121c4a1b0ebd87e040038943a0e3681000d271286c3a0e000c56ee250e83808007a8a9c4a1b058386000153894361d0700062a671286c16f40200054e771282c1c04001d9c321b058384200153894361d07024622a7
  | 7, 1, 10 => 0x1286c1620020014ae250e8380e00188a9c38250d82c4004003aac4a1b0e838003170d87486200701000e250d82c400427801c4a1d0200056b73b38004a1b058fc08006128741c040018854e250e83808f8000a9c4a1b0583808005db894ce1d1f838080070d82c1c00188b054e250d8741c2d18921c4adc0e8380800243bdc3a0e02000ec2a7
  | 7, 1, 11 => 0x128883a0e0600054e6c128741c0702001c4a1d0701c08000839dc4a1b0e8105a2b70d8741c040825454e250d82c400702001c4a1b0e838082d2db86c16b602000582a7128883a0e020b454e250d8741c6a02001c3e250d82c4004003894361d3981000d271286c3a04440ad30e9e128741c0400121c4a1b54074080015b8943a0e36800622a7
  | 7, 1, 12 => 0x1286c3a700701000e250dbe81c04001f1c4a1d07010762d243894361d0701c082d712960160e0200054e250d8741c30168a9c4a1b0e9cc00311539dc4a1d070105a76762094361d0200056e190d8741c21168a9c80250d82c082d1538943a0e022e9f22a712874dc0e0381000e250e83808883b261c4a1b059684004003895501d0701000767
  | 7, 1, 13 => 0x128883a0e000c454e5c0d8741c2f02001c4a1b0e81000fc1539dc360b07010002c70d8741c04001d454e25338741c7e188a9c4a1d0703076002439704a1b05880080071286c16040016c54e250ebec1c04000a9c381b0e8801c04083900360b11810002a7620943a0e02000ece250d82c1c06000a9c361d070b4622c153894361d071c408007
  | 7, 1, 14 => 0x128741c04001d890e250d82c0e04000a9c80250d82c0031153894361d0200056bf71299c160e0200090e77128741c6d02001c4a1d0701000767f3894360b10010002d73b8943a0e0381000e250d8741c0018985c4a1b058380803153874400e02000ec2c71286c160e023f454e771286c3a00188adc4a1b0e83800312db8943a4d0701c08007
  | 7, 1, 15 => 0x670943a0e0200090e250e83808003b2fdc4a1d070ec00312438004a0b1001c080060c0943a0e0381000e250d8741c07000c5c4a1b059680800153894361d070100102712874400e020007ae250d82e0204000a9c4a1b0e83808008039dc4a1d070006276712874f00e02000ece250d82dfe0e02001cd8400d82c0800153894781d070ec002a7
  | 7, 2, 0 => 0x128741c070211000e1b540741c04000b1c4a1b05880082d153800321b0e838122a612874f4200701000e771286c3a7302001c4a1b0583808006938943a3f07010007671286c3a0e8180054e250d8387004000a9c4a1b058805e040038741c04002dcec2c71286c3a0e000c576e250e83808003b1e5c4a8a0e8ec002b1538943a0444800562a7
  | 7, 2, 1 => 0x9436200200072c77128883a0e02001c4a1d07178007652b8943a0e03810007e7128741c041d800c2e250d874dc0e22001c360b0701074001539b0921d02000562a7000943a0e038105ac250d874400e168c5cb8250d82c08001539dc361d070105a2c71286c16040041054e250e8394e043f0a9c4a1b0e978002b52b894360e020b4722a7
  | 7, 2, 2 => 0x1e06c3a0e1d80054e250e838080083921cee250d8741c30003894361d06158562a7128741c040020090e7720094360b02001d02250e8380e040038943a0e03810760071e06c160e0200054f060d8741c04000a9c361d07084006b153834360b07010002a71286c16231001000e25450741c3b00121c4a1d070111200243894360b0701001057
  | 7, 2, 3 => 0x12874f40e0200054e6c1286c162002001c4a1b0403808001538004a1d0701c003161286c16200200020e1b0e8900800158a9c4a1d0701c08002b3894361d07424002a7128741c070200068e250e83818563b0a9cee1b0e8380031163894360e000c4722a70d8741c040042054e001282c0e04000a984a1b0588000311538943a0e020007a2a7
  | 7, 2, 4 => 0x128741c5e448014ae1b0e8fc1c04000b1c001c0d8741c061530741c2402000ec2a71299c3a0e000c490e25418741c0702001c4a1b5b010003915386c3a0e020e85a2a71286c166e1001000e250e83808005b921c4a1d07010010c15386c170b07010002a78506c3a0e0200054e190d8741c09020a9c4a1b058388400153894361d0720808007
  | 7, 2, 5 => 0x129bc160e0200054e250e8105a2b3b0a9c4b140d8741c04003894361d07002271271e06c3a0e020b454e250e8380e0c02001c4b110e8387600153a283a0e1d800582a70e8380889000b054e250d82de604000a9e20250d8741c04003894361d07010010f71286c16b60205854e250583808003b121c4a1b870741c04003894361d0743408007
  | 7, 2, 6 => 0x4086c160e0200136e250e8380e0400215c4a1b0e810002b5bb8943a7f070100048712c58361d0701000e250e83808005bc55c32250e8380e04003894361d0200056a6700094360b02000b6c490e83808005a0a9c4a1b0e824082b153894921d0701c080071286c3a0e000c5a4e250d82ce82002001cd8250e810002b243895b81d0700062487
  | 7, 2, 7 => 0x1f0d88c1c04000a9c381b058380810153c5c4a1b05810002a7
  | 8, 0, 0 => 0x128741c04000b4ec2a8128741c041d800fc2a80c894361d07030002a812a28360b07010002a812b94361d07010004881286c3a0e0601000d281286c3a0e02460002a820070361d07010002a8000943a0e020016e7671286c3a0e02001a02a81286c3a0e00158622a80c894361d070105a2a8128741c045d000ec2a81286c3a2007010009b81286c3a04000b4562a81286c921d070105a2a8
  | 8, 0, 1 => 0x12b94361d0701000798128741c04001d99a2a80e06c3a0e02000582a812a28361d070ec002a81286c3a0e02224002a8128756c0e02000ec2a8001dc4a1b0e838082d71286c3a0e020b4622a81286c3a0e04810002a812874400e03810002a81299c361d070105a2a81286c3a0e02002322a800094361d07011109871286c3a0e022c0002a80009436a80e838080071286c160e0200054488
  | 8, 0, 2 => 0x1286c3ab607010004883606c921d07010002a81286c3aef07010002a83b894361d07010760081286c921d07000622a81286c3a0e0044c622a81286c3aee07010002a81286c4e0b07010002a81286c3a0e020020e2a8003104a1b0e838080078d894361d07010002a81286c3a0e02468002a8128741c04001d9f22a81286c3a0e02001002a81286c3a0e06000622a81286c3a0e6b810002a8
  | 8, 0, 3 => 0x1286c160e02000582a81286c3a2007010005b81286c160e02000ec2a8001dc4a1b0e838003171286c3af407010002a81299c361d07000622a812a28361d070105a2a87286c3a0e02000582a812875e60e02000ec2a81286c3a0e020012a2a81286c3a0e020016e2a80006c3a2007010002c71286c3a0e023c8002a81286c3a2007178080080c894361d07000622a81286c3a0e02001e22a8
  | 8, 0, 4 => 0x943a0e02224002a73b894361d07030080081286c3a200701000a58129243a0e020ec002a81286c3a0e108ec002a80e094361d10038080080d8741c04000b4582a800094361d1f8380800736094361d02000562a81286c3a0400040562a812b70361d07000622a81286c3a0e44000622a800094361d07010007971286c160e02084002a800094361d0701000bf71286c3a0e8e010002a8
  | 8, 0, 5 => 0x1286c3a0e020b6402a81286c3a5a100380800800094361d0717800a5712a28361d07000622a81286c3a0e02000d62a812c7c361d07010002a80d8741c04000b23c2a81286c3a0e8e810002a8360943a0e02000ec2a812b7c361d07010002a8128741c0400040ec2a81286c3a200701c080080d8756c0e02000582a81286c3a0e5e010002a81286c3a7f07010002a800095141d070ec002a7
  | 8, 0, 6 => 0x3b894361d07010003181286c3a9607010002a83b894ce1b0e838080081286c3a0e020b4582a81286ca00b07010002a812875ec0e02000ec2a836094361d07010004883b89436a80e83808008450f0361d07010002a812a50360b07010002a81286c3a0e020b4ec2a81286c3a0e53810002a8001b0921d07010002a720094361d070105a2a83b8644a1b0e838080081286c3a0e000c454488
  | 8, 0, 7 => 0x20094361d07000622a812a283a0e020ec002a81286c3a0e000c5b62a81286c3a2007010002d83b8943a0e02000ec2a81286c3af607010004881286c3a0e022b8002a800094361d07030ac2a71286c160e020005498800094160e02000ec2a70d8741c04000b2442a83b894361d02000562a82e094361d10038080081286c3a0e02002422a81286c3a0e02000b62a81286c3a0e020845a2a8
  | 8, 0, 8 => 0x1286c3a0e02001682a81286c3a0e2f01000a583b895141b0e83808008000943a200701c0800712c8c361d07010002a81286c3a5a07010002a81286c160e02000722a81286c3b0107010002a81286c3a0e000c4ec2a800094360b070100048736100361d07010002a80006c3a0e12010002a71286c3a0e36810002a8128741c041d800544881286c160e02000549b81286c3a0e03810002a8
  | 8, 0, 9 => 0x128741cb302000ec2a81286c160e020002c2a8128741c04001f8ec2a8001b04a1d07010004872e094361d07010002a8000943a0e020b4ec2a71286c3a0e02002082a81286c3b2407010002a81286c3a20070105a2a81286c3a04001f8562a800094361d020b4562a71286c3a20070bc080081286c3a0e10800622a83606c3a0e02000582a812a50361d070105a2a81286c3a0e000c4582a8
  | 8, 0, 10 => 0x6c160e02000582a700094361d070105a487408943a0e02000ec2a8128741c041d800ec2a81286c160e2f010002a81286c3a0e58000622a81286c441d07010002a800094361d0701000b771286c3a0e06010ac2a800094361d0701000a671286c3a0e022e8002a81299c361d07010fc2a840894361d02000562a800094361d07024082a70d875ec0e02000582a81286c3a041d800562a8
  | 8, 0, 11 => 0x943a0e000c4ec2a7128741c0400158ec2a893894361d07010002a8000943a0e36810002a7000943a0e03810002a761094361d07010002a81286c3a2007000622a83b894361d07010007681286c3a0e020024c2a8002ac4a1b0e838080071286c3a0e02001b22a812c94361d07010002a800094361d000c4562a71286c3a0400158562a83b9004a1b0e8380800812a50361d07000622a8
  | 8, 0, 12 => 0x1286c3a0e2f0105a2a81286c3af307010002a800094361d07000624871286c921d02000562a812ca0361d07010002a81286c3a0e000c4549b80f894360b07010002a81286c160e0200054a581286c3a0c02000562a80e094360b07010002a81286c3a6e10038080081286c160e0213c002a836094361d10038080081286c3a2007010001081286c3a0e000c4549881286c3a0e020ec00488
  | 8, 0, 13 => 0x94361d07010005b71299c361d02000562a81286c3a0e0232c002a800094441d07010002a73b895281b0e838080080c8943a0e02000ec2a81286c3a0e02324002a8129243a0e02000ec2a800094ce1d07010fc2a71286c3a0e000c5c22a80d8741c04001f8582a80006c3a0e020b4582a70c894361d02000562a836094361d0701000a681286c3a0e02002442a8128741c0c02000ec2a8
  | 8, 0, 14 => 0x1286c3a9a07010002a8001dc4a1d0701000767128741c04000c4ec2a80e094361d070105a2a81286c3a0444000562a800064361d07084002a71299c3a0e02000ec2a8001004a1b05810002a73b894361d07012340083b894361d100380800800094361d07010006178b894361d07010002a80d8741c041d800582a81286c3a0e0601000488001dc4a1b0e810002b71286c3a04000c4562a8
  | 8, 0, 15 => 0x36095ca1d07010002a80c894361d0701000bf800094361d0701000bb7128741c04001d9642a8128741c0444000ec2a81286c160e020005a2a80006c3a0e000c4582a70d8741c0400158582a8000943a0e020ec0048706894361d07010002a800094361d0701c080071286c3a0e2f000622a81286c3a6e07010002a80c894361d07010004880d8741c5e020e8002a800094361d070c0002a7
  | 8, 1, 0 => 0x128741c04001d8544881286e581d07010002a812a283a0e02000ec2a81286c3a2007010007e80d8741c0c02000582a812b94361d070105a2a812cac361d07010002a800094361d10038082d795094361d07010002a81286c3a04000ac5448812ca4361d07010002a812a28361d02000562a81286c3a0e02000624881286c3aac07010002a81286c3a2007010880081299c361d0701000488
  | 8, 1, 1 => 0x1286c162307010002a800094360e02000722a700094360b10010002a712a28361d07010004881286c3a0e020c0002a800094361d07018002a736094361d070c0002a80c86c3a0e02084002a840894361d10038080080c86c3a0e02000582a81286c3a2007010760081286c3a0e000c55e2a81286c3a0e02001862a81286c3a0e000c454a580e094361d07000622a812cb4361d07010002a8
  | 8, 1, 2 => 0xd8741c0444000582a871094361d07010002a81286c3a04000acec2a812b94361d07000622a812cb8361d07010002a80d8741c0c12010002a8128741c04001d8551581286c3a0e02110002a8000004a1d0701c0800600094361d10038003171286c3a200701000568001dc361d07010002c70d8741c04000c4582a81286c3ab6070105a2a83386c3a0e02000582a83b894361d0717808008
  | 8, 1, 3 => 0x670943a0e02000ec2a81286c3a0e000b4622a8128741c0410800ec2a83b8704a1b0e83808008128741c04001d8582a81286c3a20070300800836094360b07010002a81286c160e02000202a81286c3a0e59810002a81286c3abd07010002a81286c3a0410800562a800094ce1d07010004871286c3a04000ac582a8200943a0e02000ec2a812a0c361d10038080081286c3a3f0701000488
  | 8, 1, 4 => 0x12a50361d02000562a81286c167407010002a80006c3a0e020e8002a712b943a0e020ec002a81286c3a0e02000d02a81286c3a0e03010002a81286c3a2007010008580c894361d10038080081286c3a0e02000ec4881286c3ab607000622a812cbc361d07010002a812c44361d07010002a81286c921d10038080084506c3a0e02000582a800094361d0701000d2720094361d0701000488
  | 8, 1, 5 => 0x2006c3a0e02000582a812874400e02000ec2a81286c3a04000ac54988000943a04000acec2a71286c3a200701110008128741c0c36810002a8000f0361d07010002a736094361d070105a2a812a503a0e02000ec2a83b894360b07010002a812a0c361d07010002a800034361d07010002a73b895ca1b0e838080081286c3a0e02002602a81286c3a2007010003181299c361d1003808008
  | 8, 1, 6 => 0x1286c3a2007010004883b894361d5b0380800812a28361d10038080081286c3a0e000c45512899094361d07010002a800094361d02000564871286c3a0c39810002a812cc4361d07010002a81286c3af6070105a2a812a50361d07010004881286c3a04000ac549b81286c3a0e02002262a80d8741c04001d8582a8128741c04001d8549881286c3aca07010002a82006c3a0e02084002a8
  | 8, 1, 7 => 0x40894360b07010002a812b94ce1d07010002a81286c160e020ec002a81286c981d07010002a812ccc361d07010002a836094361d07000622a81286c160e02000fc2a81286c3a0e00040622a8129f4360b07010002a81286d501d07010002a8000943a0e02000ec48700094360b070105a2a7128741c04001d8549b8128741c04002dcec2a81286c160e02000547c81286c3af607030002a8
  | 8, 1, 8 => 0x4f094361d07010002a80006c3a04000ac582a70c870361d07010002a81286c3a5e02000562a84a06c3a0e02000582a89a094361d07010002a800070361d07010202a700204361d07010009b70e06c921d07010002a81286c3af607000622a80c894441d07010002a80d8741c04000b2322a81286c3ada07010002a8000004a1b058800800612b70361d07010002a81286c3a0e02001642a8
  | 8, 1, 9 => 0xe094361d02000562a812918361d07010002a83b9b04a1b0e8380800800094360b5b010002a71286c3a2007010420081286c3a0e5e010004880e094361d07030082a83b894361d07000622a81286c3a2007010002c800095281d0701000487000741c04001d8582a7128741c5e02000ec2a81286c3a20070100076800094360b07000622a70d874400e02000582a81286c160e02000ac2a8
  | 8, 1, 10 => 0xc894360b07010002a8128741c04001d854a5871094361d07000622a80e0943a0e02000ec2a81286c920b07010002a81286c3a0e060ec002a81299c361d0701000bb80006c3a0e020005848740894361d070105a2a81286c3a3f07010002a81286c3a04000ac54a581286c3a0e020ec5a2a81286c3a0e020016e7681286c3a0e2f010004881286c3a0e02180002a81286c160e06010002a8
  | 8, 1, 11 => 0x1286c160e02000622a81299c360b07010002a81286c3a0e020b66e2a81286c3abd07000622a81286df40b07010002a89b094361d07010002a81286c3a0e001f8622a8128741c5e02224002a81286c3a0e020b6602a812a50361d100380800812a28361d07010006181286c3a0e02002402a800094361d070b4622a71286c3a0e02001b62a81286c3a0e9a810002a83b894361d7b03808008
  | 8, 1, 12 => 0x9c894361d07010002a89c094361d07010002a80d8741c5e02000582a812b943a0e02000ec2a81286c3a2007010009881286c3a0e060105a2a867094361d07010002a81286c160e02220002a81286c3a0e02390002a840894361d07000622a8000943a2007010007671286c3a0e1d800622a80e094361d0701000488001dc4a1b0583808007
  | 9, 0, 0 => 0x1286c3a0e02000202a81286c3ab607010002a81286c3a0e020005a2a812b94361d07010002a800094361d10038080071286c3a0e0200054a580e094361d07010002a80006c3a0e02000582a71286c3a0e2f010002a800094361d07010004871286c3a0e02000549b81286c3a0e0200054988000943a0e02000ec2a71286c3a2007010002a800094361d02000562a712a50361d07010002a8
  | 9, 0, 1 => 0x1dc4a1b0e838080071286c3a0e02000622a81299c361d07010002a80c894361d07010002a81286c921d07010002a81286c3a0e06010002a800094361d07000622a71286c3a0e02000ac2a840894361d07010002a81286c3a0e020ec002a81286c3a0e02000fc2a800094361d070105a2a73b894361d07010002a800094360b07010002a71286c3af607010002a836094361d07010002a8
  | 9, 0, 2 => 0x1286c3a0e02084002a81286c3a0e02000582a81286c3a0e02000ec2a820094361d07010002a81286c3a0e020005448812a28361d07010002a81286c3a0e02220002a8
  | 10, 0, 0 => 0x94361d07010002a7
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 31
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 76
  | 9 => 76
  | 10 => 67
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff0249ffd1124ceda001d3ba8103fffffd53eeef3ffffffdebe76ecfffffffff3324ffffffff3bb9302aaafc543eeef2afc55e5ebe76ec55578eaf0ccdb578eae68d666cfffffffffcfff6fffffffffdbffffaaabf150f3324abf157972b99301555e3abe333ed5e3ab9a3799b3f
  | 0, 1 => 0xfff36de63fc12ffffe55fc45fc2b33324e64f0f27324e6ae4caf8f5fffffe04aaab8ffffffe28e15ab3ffffffffffffffffffffffffffffcfdb7fb3ffdbfdb7fffff6ffffffc092553444933b680054ae2040fffffeafaeefbffffffeade77efff3f6daacbbb6ff6dfffab59dfbf
  | 0, 2 => 0xfdffbe0422200ffbfffe2001120151561aac3336d561ab9a3599b3fffabf80422200effb57820011202a8090543444922b400054ae2040ffffffff33300ffffffff32b9303fffffffffffffffffffffffffffff02480400000ceda00000000001555e3810000015e3ab980000000
  | 0, 3 => 0xffffffff3ffdbfffffffff6fffffff3b6e74f0f273b6e6ae4caf8f5f0f125e23fc12f125e55fc45fc2bfffffabebbbefffffffab79dfbfff0249ffd1124fffe001fffe8103fffffd53eeef33b6e6ad4ae70e4ffffff54fbbbcfffffff7af9dbb3ffffffffccc93fffffffceee4c0
  | 0, 4 => 0xfdffbfffbfffbffbffffffeffffffd5f3fff777ff7f7ab9f7ffbb7ffffffe0422200ffffffe20011203fffff81088803ffffff88004480fcfdb60022200fdb7ffe20011203fc09255344493fff8005ebe2040aaabf00022200abf157820011203fffffffffffff3b6e6af4eef8f5
  | 0, 5 => 0xfffffe0422200cedb9aa00010202aaafc543eeef2afc55e5cae74e4aaa8715073304a87151972199300000007ef777fc00000077ffbb7f33336c66c3c36336c6546cd41c2bffffffffffffc09200010240000ff57cfffdddffceda8a3d3bae1d7fffff81088803ffffff88004480
  | 0, 6 => 0xfefff7fbffffffff7ffffffffffffd5f3fff777ff7f7ab9f7ffbb7fff57cfffdddffdfdeae7dffeedfd540822be000811a280020688000fffffe0422200ffffffe20011203f00007ec4440332480074caa04055540eaf04443540ea868506244eaaafc543ccc92afc55e5ebe64c0
  | 0, 7 => 0xffcedbfffd3edcedb9abd3bbe3d403f6daacbbb6c0007ffa141dfbf00fdb6002eedb3125ffe2c457efffeafe01088803fffd5e08004480aa024150d1124abf00017af88103fffff81088802afe55e0800448003024804c0024024800000900003f3f6dfecfff6ff6dfffffdbffff
  | 0, 8 => 0xffffff54f3324fffffff72b99303ff3b6e74f0f27fffe6aeccaf8f5ff0249ffd1124ceda001d3ba8102aaafc543eeef22b444a54ae70e4fffffe0422200effbdfa20011203fbffdfeffffffffdffffffffffffffffffff3324cedb9abd3bb8303fffffe74f8f27ffffffeccafcf5
  | 0, 9 => 0xa8a9b1503bb98a9b15797a69dbb3fc0927ff444922b600054ae2040ffabf9fffbbbceffb579fbfbdbb3fc09267440403fff8006ccaa040fffffeaf2eedbffffffead677efc000005414441000000054862040ff02480400000fffe00020000003fc0927ff4449009200010240000
  | 0, 10 => 0x55578eaf8ccfb578eae68de66cfc000e0002222e00e00180238122c55578eaf8ccfb578eae68de66cfffc0927ff444933b680074eea040aaabf150fbbbcabf15797af9dbb2aaafc543eeef2afc55e5ebe76ecff0249ddd1124ceda001d3ba8103fbffdfeffffffffdfffffffffff
  | 0, 11 => 0xffffffddffbfdcedb9abd3bbe3d7ffffffffffffeafe55e5ebe76ec55540eaf0ccdb540ea8685066cffffffffffffffffffffffceefcf5000000000000031246542c441c2bfffffffffffff7f7efbf7fffbffffabf80422200ffff57820011203ffffffffccc93ffffffffffe4c0
  | 0, 12 => 0xff57cfffdddfffffeae7fffeedffffbfeffffeff73b6e6af4eef8f555a9b8af2aa98540f57885075ab00000000000000c490000b110000ff0249ffd1124fffe655fffe9d2803f6d800bbb6c00066a800058b5ffabf9fffbbbc024800040900002aaafc002aaae2afc55e0a3856ac
  | 0, 13 => 0xff57cfffdddfffffeae7fffeedfffffffffffffffbfef7efefefefdff0249ffd1124fffe001fffe8103ffffffffccc93ffffffffffe4c0000000ab0444300000008506244ffd5f3fff777ff3b6a28f4eeb875ff0249ffd11240249ffe40917efc000000000000000000000000000
  | 0, 14 => 0xfdb7fffbf6ffffc03f6d800bbb6c0007ff80005fbf000001fb555470000001d71ea54ff00007ec44403f6d8007fdba040cccc93993c3c9cc939ab932be3d7ff3b6f77f4fb73b6e6af4eef8f5fffffffff3324cedb9abd3bb8303ff7f7ffff7fff3b6e6af4eef8f5
  | 0, 15 => 0xee0241d9d1124eff2001fbfa8101540822be000815e380023798000fffffffffffffffffffffffffffff3f6dfecfff6c0000001000000055578f5451104578eae752188103fc0927ff444937f780077ffa040ffcedbfffd3ed024800040900003fffffffffffff3b6ffff4eeffff
  | 1, 0 => 0xff0248040ccdbfffe00020006cfffffffffffffff3b6e6af4eef8f555578eaf8ccfb468a8a281a260d6a9591d435559eafc2a1debe2953fffffffffffffffff9abffffe3d7feafe7ffeeef33b6c4a74eef0e4fffffffffffffffffffe6091120157f6fabcbbb6d503fffa141dfbf
  | 1, 1 => 0xff0249ffd1124effa001fbfa8103fffff812aaae3ffffff8a3856aceeced3d9fd3edced39abd3bbe3d6aaafc543eeef1591aa1b1658913faf365f2ffd36fbf5e55fefdfd2bfeafe7ffeeef3fffd5e7ffff6ecff0249ffd1124abf80017af88103ffffffffffffd5f3ab9b37d9b3f
  | 1, 2 => 0xcccc93993c3c9cc939ab932be3d7bb3b4f67f4fb7bfce6afefef8f50000015051104000000152188103ffffffffffffffff8007fffa040aaabf0ab26643abf1578a507364ffffffffffffff3b6e6af4eef8f500038000888b8038006008e048b3fc0927ff44493fff8007ceea040
  | 1, 3 => 0xfffffffffffffcedb9abd3bbe3d7fffffd53ccc93ffffffdebe64c0005407fbdddff0000a87dffeedfc000002ac1110c00000021418913fffffe0422200024800000000003740826fe404837e780067fba040aaabf150fbbbcabf15797af9dbb1555e3abe333ec08200000200000
  | 1, 4 => 0xff57cfffdddfffffeae7fffeedffffffffffccc9009200010240000aaabf150fbbbc02400004090000156a8e2be888815e3d462379c4800031240002c1231246542c441c2bff3b681080803fffe6a88004080ff024954d1124fffe0017af88103fffffffffcfb73b6e6af4eef8f5
  | 1, 5 => 0x55540eaf04443540ea868506244eaaafc543eeef2afc0005ebe2040fffffffffffff024800040906cff773a6efef0fa77e7e6ae7fbf8f5cccc93993c3c9fdb7fffbf6ffffc03f6d800aaa600007ff800056ac55540eaf00000540ea86850600000000000000003f6d8006fdba040
  | 1, 6 => 0xfffffffffffff0249ffe40917eff777e7efef3fef7e7efbe7fbfbfffffffffffffff024957840915ab0000000003336c00000000001b3faafff750fffffabf1fff7af9fffc02a6c000aaa6000055e000056ac55578eaf04443578eae68506244d555e3abe333ed5e3ab9a3799b3f
  | 1, 7 => 0xffffff54fbbbc024800040900003fffff81088803ffffff88004480dddc9fbf3c7cbdc9fbaf972fe7dffeafe7ffeeef2afe55e5ebe76ecff57cfffdddff02480004090000157fefabebbbed5e3fffa379dfbf00fdb6002eedb0001ffe00017efc000007ef777fc00000056be326c
  | 1, 8 => 0xaaabf150fb3acabf15797af9d392abffdd43ffffeafc7ffdebe7fffcccc93993c3c9cc939ab932be3d403f6d800bbb6ff6dfffefdbffff00a8300022200000151800011203fffffffffffffffffffffffffffff0249ffd1124024800040900003ffffffffffffc09200010240000
  | 1, 9 => 0xff0249ffd1124fffe001fffe8103fffff810bbb6fffffff88005fbf00fdb600222000001ffe00011203ffffffffffffd5f3ab9b37d9b3faa03c150d99bcabf00617af8c9b3777e7efef3fef3a6e6ae4eaf8f5fffffffffffffabf80017af88103fc09255344492afe0005ebe2040
  | 1, 10 => 0xffabf9fffbbbcffff579ffffdbb3fc0927ff44493fff8005ebe2040aaabf150fbbbcabf15797af9dbb0000007ef666f000000077ffb26cff0249ffd1124fffe001fffe8103ffffffffffffc0920001024000000fdb6002eedb5407ffe85077efc015018001110c0002a180000913
  | 1, 11 => 0xffabf954fbbbcffff5797af9dbb3c3c49788ff04bc497957f117f0aff0249ffd1124fffe001fffe8103fd593fff5559ffffaa1ffffa953550008af00000540e00085060003bbbfce64f8f27bfcf7eeccafcf500000000000005406a868506244c0000000000003f6dab9efdbbb7f
  | 1, 12 => 0xf0f125f27fd16f125e55fe5dfd2bffffffffffffc0922b990241b3fffcedbfffd3edffff9abffffe3d6222e4442e2ee22e445a46ba72ecff0249ffd5567fffe001fffea54ffffffabc9990fffffffa941cd9355540e0400000540ea86000000000000000000003f6dd5e6fdbf6ec
  | 1, 13 => 0xdddf9f9d3c3c9df9fbef932be3d7bbbfcf67feff73b4e6af4eef8f50000000000000fdb7fff3a69dbb3fc0927ff44493fff8007fffa040fffffffffffff0248000c596244ffc09277744493fff8007efea040ff0249ffd1124fffea87fffea54ffd593fff5559c09200010240000
  | 1, 14 => 0xfffffe042eedbffffffe20017effbbbfcf67feff7bfcf7efefefefd00fdb6002eedb0001ffe00017eff333e4e66f2fe73e4e7ae6fafafdccfdb7993efdbcc93fff932bfffeaaafc440e8e22afc55e4c8a74e400000062c1c3600000004cd40c2bfc0925534449009200010240000
  | 1, 15 => 0xfffffffffffffffffffe60911203ffffffffffffc0927ff9024448055578eaf8ccfb578eae68de66cfccccdb19b0f0d8cdb1951b35070aff0249ffd1124fffe001fffe8103fffffffffffffffffffffffffff005586000ccdb0000ae600006cfffc0927ff44492afe0005ebe2040
  | 2, 0 => 0x1ffe00017efffffff8109990fffffff88004d93fffffffffffff024800040900000888181010c01081810418040400aaabf150fffffabf15797af9ffffffffffffffffc09254610244480ffffff9d3e3c9cedb9ab932be3d7ffffffffffffc0921951024070a
  | 2, 1 => 0xfffffffffffff0248a864090244f3000066440403f6d8006fdba0400000000000000fdb7fffbf6ffffc03f6d800bbb6c00055e000056acfffffe0422200ffffffe20011203fffff81088803ffffffa941cd93aaabf150fbbbcabf15797af99300000007ef777fc00000077ffbb7f
  | 2, 2 => 0xffffffbfbeffbfffffffbfefffff33324e64f0f27f6de6aefdbf8f500fdb6002eedb0000000000000000000000000003f6de6aefdbf8f5fffffffffffff564ea86c596244d55503abc1110c00200000000000ffabf9fff3324ffff579ffff93000000000000003f6dfffefdbe4c0
  | 2, 3 => 0xffffffffffffffffeae7fffeedfc000002ae333ec00000023799b3ffffffffffffffffffffffffffffffffffd53eeef2afe55e5ebe76ecfffffffffffffffffffffffffffc0000000000002a6c55e4e9a76ec00000150d99bc00000015af8c9b2aa2b4543e4eb2afc44a5ebe70e4
  | 2, 4 => 0xfffffffffbbbcfffffffffffdbb0444030980100840308101010102ff57ceaf8ccfbfffeae6ade66cfffffffffffffffffffffffffffffffabf9fffbbbcfffe001fffe8100000007ef4449000000077ffa0400031240002c12000065400001c2aaaa1c541ccc12a1c5465c8664c0
  | 2, 5 => 0xff03c9ffd99bcfffe061fffec9b3fd5f3fff777fffff8007fffa040ff57cfffd1124fffeae7fffe8103fc0922be00083fff8002b798000ffdfdffffdfffffffbefffffeffffffffffffffffffffffbb7ddfbffffffffffffffffff579ffffdbb3ffbfeffffeff7ffff7efffffefd
  | 2, 6 => 0xaaa8700022200a87151820011203fffffffffcfb7fffffffffffcf5fffffffffffffabf95797af9dbb3ffffff77feff7fffffffefefefdfffffffff3324fffe001fffe8103fffffffffffffffffffffffe4c0fffffffffffffffffffffffffffea801054144412a1c0005c862040
  | 2, 7 => 0xffffffffffffffffffff7af9dbb3fffffabe88883ffffffab79c480
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff0001ffc0000cc0000183000000000ff800eeef00ff81f9e3e76ecfffc01ffc0000fc01f8183000000000fc000eeef00fc01e1e3e76ec00038e0000000038e06600000003fff007e0fff03f007e07fc07ff00003f0000000003f007800000000000e381e000ec0e38198039800f
  | 0, 1 => 0xfff001e03fc00fc01e01fc01fc0333300660f0f0330066060c078f0fffffe0000038ffffffe00e00030000ff81eeeefc0ff81f9e3ff6effcfc01f83ffc0fc01f81ff01ffc3fc00000000003300000000000000003fe078003b03fe07e00e6003ff3f0000000003f007e000000000
  | 0, 2 => 0xfcff8e0000000ff8ffe600000000000000000000000000000000000ff03f00000000cff007800000000000000000000000000000000000fffffff800000fffffff83000003fff007fffff03f007e07fc07ff0ff00000000000cc0000000000000000e3800000000e381980000000
  | 0, 3 => 0xfffffff83ffc0fffffffff01ffc3ff300660f0f0330066060c078f0f0f001e03fc00f001e01fc01fc03fffff81e000efffffff8039800fff0001ffc0000fffe001fffe0003fffff800eeef3300660000070e0fffffe003bbbcffffffe78f9dbb3ffffffff00003ffffffe0c00000
  | 0, 4 => 0xfcff8fffbfffbff8ffe7ffe7fffffc0007ff0000330000060c00000fffffe0000000ffffffe00000000000ff800000000ff81f80000000fcfc000000000fc01f8000000003fc00000000003fff8001e3e00000003f0000000003f007800000003fffffffffffff30066060c078f0
  | 0, 5 => 0xfffffe0000000cc0198000000000000fc000eeef00fc01e000070e0fffc71f87ffc4fc71f99ff19ffc0000007ffffffc0000007fffffff3333fe67c3c3f33fe67e7cfe1c3fffffffffffffc00000000000000ff0001ffc0000cc0000183000003fff0000000003ffffe000000000
  | 0, 6 => 0xfcfc01f83ffc0fc01f81ff01ffc0000e381e000ec0e38198039800fff038fffc003bcf8e06783e6003c0000001e0000000000000000000fffc000000000fc01f8000000003f00007e00000330000060c00000fffc0fffc4443fc0ff878706244c000fc000000000fc01e1e3e0000
  | 0, 7 => 0xffcc01fffc3c0cc019818301e3c003ffffffffffc0007ffe1c1ffff00fffe003ffff33ffffe7cfffffffc0fc00000003fff81e00000000000000000000003f000078f80003fffff800000000fc01e000000000303fe07c003f03fe07e00fe003c00000000eee000000001e0076e0
  | 0, 8 => 0xfffffe0000000ffffffe00000003ff300660f0f03fffe6060c078f0cc00019f80000cc0000183000000000fc000eeef0000000000070e0fffffe0000000cff19f800000000000fc000eeef00fc01e1e3e76ecfffc01ffc0000cc0198183000003fffffe60f0f03ffffffe0c078f0
  | 0, 9 => 0x3bb8000000007801db83fc0007ff0000000000000000000ff03f1fffbbbccff0079fbf9dbb3fc00066000003fff80060c00000fffffe0000000ffffffe00000003fff007e1fff13f007e07fc67ff0ff00000000000fffe00000000003fc0007ff0000000000000000000
  | 0, 10 => 0x780000000000000000000000e0000000e00e00180038000c0000000780000038e00000e600000000001e0000000000000000000000000003bb8003f000078f9db8000000000eee000000001e0076e0ff00019800000cc0000183000003f3ffc7e0ffff3ffc7fe7ffe7ffc
  | 0, 11 => 0xffffff983fbfccc019818301e3c3ffffffffffffc0fc01e1e3e76ecfffc0fffffffffc0ff878707fffffffffffffffffffffffe0c078f0000000000000033fe67e7cfe1c3ffffffffffffff3e3e79e0f9f8ff0003f0000000003fe07800000003fff007ff00003ffffe07fff8000
  | 0, 12 => 0xff038fffc003bfffe067fffe003fff3fc7fffeff330066060c078f0ff03f1fffbbbcfc0e0798707dbb00000000000000cff8001f3f8000ff0001ffc0000fffe67ffffe1c3c03fff800ffffc000660000078f0ff03f1fffbbbc000000000000000000fc000000e00fc01e0038000c
  | 0, 13 => 0xff0001ffc0000fffe001fffe0003fffffffffffff3fc67e7efe7efc000000078000003fe00078fe0003ffffffff00003ffffffffff8000000001ffc444300000018706244ffc0e3fff000ef30000060c00000ff0001ffc00000001ffe0001fffffff007e111103f007e061c00910
  | 0, 14 => 0xffffffffffffffc03fff800ffffc0007ff80007fff000001fffffc70000001ff1fffcff00007e000003f000007fc00000000000003838000000000001c383ff300660f0f0330066060c078f0ffffffffc0000cc0198183000003ff3e3ffff0fef30066060c078f0
  | 0, 15 => 0xcc00019800000cff0001fbf800000000001e000000e380000398000fffc01fffffc0fffff81ffffffc3f3f007e0fff000000000000000000038ff87ffc4038e067ff19ffc3fc0007ff000033e380060f98000ffcc01fffc3c0000000000000003fffffffffffff3007ffe0c07fff
  | 1, 0 => 0xff0000003fffffffe0000001ffff333ffe7efefff30066060c078f000038e078003b00000000000000003f038001110c0fc7e19e3e0913fffffffffffffffff981ffffe3c3fc0fc7ffeeef330000060c070e0fffffffffffffffffffe00000003ffffffffffffff03fffe1c1ffff
  | 1, 1 => 0xff0001ffc0000cff0001fbf80000000ff800000e00ff81f8038000ccccc01983c3c0cc019818301e3c0000fc000eeef3f03fe1e1c18913f0f001e03fc00f001e01fc01fc03fc0fc7ffeeef3fff81e7ffff6ecff0001ffc000003f000078f80003ffffffffffffc0e38198039800f
  | 1, 2 => 0xcccc019800000cc019818300000333300660f0f033fc6607efe78f0000001f87ffc40000001ff19ffc3ffffffffffffffff8007fff80000003f1ffc444303f00798706244c000ff81eeeefc000000000070e0ffff81f844478ff81fe187e02473fc0007ff00003fff80060c00000
  | 1, 3 => 0xfffc01fffffc0cc019818301e3c3fffff80000003ffffff9e3e000000fc0ffffffff0001f87fffffffffff007ff1110ff007e061c18913fffffe00000000000000000000033000067e000033e380060f980000003f0000003803f007878f80030000e381e000ec00000000000000
  | 1, 4 => 0x38e078003b03fe06678fe003fffffffff00000000000000000000003f0003bbbc00000000000000003f1c01efff100e3fe60039fff00033fe0003c3f33fe67e7cfe1c3fff30000000003fffe6000000000000000000000003fe00078f80003fffffffff0f0330066060c078f0
  | 1, 5 => 0xe0780003000e0060006000c000fc000eeef00fc0001e3e0000fffffffffffff00000000001ffff3330067ef0f033e3e6060f9f8f0cccc01983c3c0ffffffffffffffc03fff800eeef00007ff800076ecfffc0fffc0000fc0ff87870600000000000000003fff8007fff8000
  | 1, 6 => 0xfffffffffffff0001ffe0001ffff333e3e7ef0fef3e3e79e0f9f8fffffffffffffff00000780001dbb000000000ffffc00000000007fff00fffe003ffff03f1ffe78f9fffc000fc000eeef000001e000076ecffff8fffc4443ff8ffe78706244ffffe3fff111effe3ff9e1f9891f
  | 1, 7 => 0xfffffe003bbbc000000000000003ffffffe111103ffffffe1c00910fffc0ffffc7c3fc0ff878707e7cffc0fc7ffeeef00fc01e1e3e76ecff038fffc003b00000000000000003fff81effffc0e3fff8039fffffffffff87fffffc01fff8701fffc000007ffffffc0000001e3e76ec
  | 1, 8 => 0x3f0003838003f007878f9c380000ff800eeefc0fc01f9e3e76effffc01f87c7c0fc01f818701e7c003fff800fffffffffffffffffff00fc70003ffc40001f980001ffc3ffffffff000efffffffffff800f0000000780000000000000000003ffffffffffffff007e061c00910
  | 1, 9 => 0xfffc01ffc4440fffff81fffe2443fffff800fffffffffff80007fff00fffe00000000001ffe00000003ffffffffffffc00000000000000000380000003803f006078f80033333e3e7ef0fef30066060c078f0fffffffffffff03f000078f80003fc000000000000fc0001e3e0000
  | 1, 10 => 0x3f007bbbbc03fe07878ffdbb3fc0007ff00003fff8001e3e00000003f0003bbbc00000007801db80000007ffeeef00000007ffff6ecff0001ffc0000fc00001ff000000000ff81eeeefc0000000000000000fffe003fffffc0ffff8707fffc03f038001110c0007e180000913
  | 1, 11 => 0xff03f0003bbbcfffe07878f9dbb3fff007e1ff103f007e07fc07f10ff00000780000fffe00078fe0003fff03fff1110fffffe1ffff8913ff0001ffc0000fc0e00187060003333fc660f0f033fc67e60c078f00000000000000fc0ff878706244c0000000000003fff819ffff800f
  | 1, 12 => 0xf0f001f87ffc4f001e01ff19ffc3ffffffffffffc0000198000000fffcc01fffc3c0ffff981ffffe3c0000e0000e0ee00e0018003870ecff0001ffc4443fffe001fffe244fffffffff1110fffffffe1c18913fffc0e0000000fc0ff86000000000000000000003fff81e7ffff6ec
  | 1, 13 => 0xcccf8f983c3c0cf8f9e78301e3c3333fc660feff330066060c078f00000000000000ffffffe78f9dbb3fc0007ff000000ff8001e3f8000fffffffffffff00000018706244ffc00066000003fff8007efe0000ff0001ffc0000fffff87fffe244ffff03fff1110c00000000000000
  | 1, 14 => 0xfffffe000003bffffffe0000003f333fc660feff33fc67e7efe7efc0003fe003bbbf000007e0001dbbf333e0660f0fe33e067860f878fcccffff983ffffcc01fff8301fffc000fc000e0e000fc01e000070e000000067c3c3f00000007cfe1c3ffc0000000000000000000000000
  | 1, 15 => 0xffffffffffffffc01f8000000003ffffffffffffc0007ff8000000000038e078003b000000000000000000ff81e0e0fc0ff81f9e3f860fcc00019f80000cffe001fbfe0003ffffffffffffff007e07fc07ff000038e000003b00000660000003c0000001e000000fc0001e3e0000
  | 2, 0 => 0x1ffe0001fffffffff8001110fffffff80000913fffc01fffffc0000000000000000ccc1c1810f010c1c1861f0607000003f0003ffff03f007878f9ffffffffffffffffc0007e600007ff0ffffff983c3c0cc019818301e3c3ffffffffffffc00019f8000070f
  | 2, 1 => 0xfffffffffffff0001f860000244f3000066000003fff8007fff8000000000000000003fe07e78ffdbbc03fff800ffffc00001e000076ecfffffe0000000fc01f8000000003fffff80000003ffffffe1c189130003f0003bbbc03f007878f800000000001eeeefc0000001e3ff6ef
  | 2, 2 => 0xffffff9fbc3fbfffffff83e7e3ff33300660f0f03fffe607ffff8f000fffe003ffff0000000000000000000000000003fffe607ffff8f0ffffffffffffffc0ff878706244ffff03fff1110c00000000000000ff03f1ffc0000fffe079fffe00000000000000003ffffffffff8000
  | 2, 3 => 0xffffffffffffffffe067fffe003c0000001e000ec0000000039800ffffffffffffff03fe07e78ffdbbffffff800eeef00fc01e1e3e76ecfffffe07bbbbfffffffe78ffdbbc00000000000000fc01e1e3e76ec000000003bbbc000000078f9dbb000000000e0e000fc0001e3e70e0
  | 2, 4 => 0xfffffffffbbbcfffffffffffdbb0ccc0399f0100cc0398181018103ff038e078003bfffe06600e6003f333ffe7efefff3ffe7ffefffeffff03f1fffbbbcfffe001fffe0000000007ff000000000007fff80000033fe0003c3f000067e00001c3c0001c000eee1001c0061e0676e0
  | 2, 5 => 0xff0381ffc0038fffe061fffe0033fc0e3fff000effff8007fff8000ff038fffc0000fffe067fffe0003fc00001e00003fff80000398000ffcf8ffffc3fbffff9e7ffffe3fffffffffffffffffffff8039800fffffffffffffffffe079ffffdbb3ff3fc7fffeff3fffe7e7ffffefc
  | 2, 6 => 0xfffc700000000fc71f9800000003fffffffff0f03fffffffffff8f00003fe07bbbbf03f007878f9dbb3fffffe60feff3fffffffefe7efcffffffffc0000fffe001fffe0003fffffffffffffffffffffff8000ff03fffffbbbffffe07fffffdbbffc0007e100003f1c0007fc60000
  | 2, 7 => 0xfffffffffffffffffffe78f9dbb3fffff81e00003ffffff80398000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 110 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 110 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 314 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 314 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 314 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 314 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 17
  | 6 => 113
  | 7 => 509
  | 8 => 552
  | 9 => 21
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfbd84e6ff0c1762deba89748d5e2fc2ed1294fbacab383fcbe731a82ab34be82739ba8666f8be0fb6114a4ec3f4c00b43a2dbc4130aaea522f1ac0801aa0b926113bb96e
  | 6, 0 => 0x90ffdf7990cd020d8d85ce9d8baebd9a8abe05528aabbc3c880fe6dd84de777b817c5bf27f87326d7c933a247c3bf71076a9c5bb768bcfa2741a191f73a53a366dedd3686b53a06068b816ed6523587862ecb5355ba66f1c5a3cd13356b4dafe54a3351751e4fc78513a775b4c64baff4b5aa41b4a6805ee491ff07a48af3edb45587f2444773619432bb0ba4146a5ea3f2933523e2c86463d2998a1353abf5134b04b0b32e32cd531478d4f30e694442e3a6f7f2cf58a1b2ca22fd82ba2aa7c28fc4ff82763fd872736397e23e3ed9b22b9b57e21fe232b1e17ffed1c34855517f35a3d13da11b2138f25b411292d330d49d6b806c11ca4031df0d201530e38
  | 6, 1 => 0xfb639f45f96601dbf9285029f0e04bedeb924926eb1a2d41e929378ee6eb0f6fe6defe61e6b7a908e5fc3eaae0ddfa37d90b45acd5a4245ed3cd135bd3c176aecf6d93d4cf3eed38ccf10f1fcb83f1d5c50b7203bfbced6fbe509412bd149afcbcb7e9bebc4f0119b8fb3d43afd9b580afcfbc54ad81de3baaa32b30a987cc28a8c1f62ca8a18b12a7a55156a59c411fa4d16187a4295ec4a191d73b9eccb9ae9d48b8da9d1cea3f9b7300bf9ac9a34d9aa4129594dd901694035f6c929759e69258d53e
  | 7, 0 => 0x2290d0282282bc81225eb2ef224177ba222c149521b1e92b21af3d442174f911213bbbe8210621ad20ed1b2620e0c9551fc59bb91fb56d7a1f9bf2161f3c79491e3e88b51e107f421dcb5c7b1dc91a061d85a3a91cc2cd331caf01861c885ade1c71e4881bf5e1041becb5601bc284e21b81a0291aefe2661a8af6b418c6294d17ca85541720c06616c35a6e16a275c11441992f13df3c7d137d159a12373fbc120d0f3e114719e50fe08cab0e5433ea0e150fb00d4704aa0ced001d0ccb350e0c51f0e90b7620ce0ab98f270894833f07b804be0752c67506cb4f900653c13a063f2fa1060a6a3f052a474c0442b31802a25cfc0177420700e3454100566ad5
  | 7, 1 => 0x43e0e87f439c28ad42f53092428e54414289057641a7ad0b418a98c24176ab5840f555e240ea1b1a40dd688c4062af313fd08c5a3ef440913dab0aa53d6ff4f33d3c9da33d0212c33c36f7a03c1464d73b9b85be3a89454f39cb3c17383f350d377d4003376b1c6235f41fb034ae8a7e341521d833ad2bb433aa2ff733153461328181fc326ed53f325efb9031e6101a31800fbb3159e50530e893b330be63352cc663a72c6d3d172c5edd722bb7946e2b9e54142b4d2cc72aaba1ed2a9d14172a23a6d42a11350a29e3487529ad7ce729689b0728a5b40b279bda772728d3aa266958b525ab56a8258732fe254d36b0249b1c8a23981680231f235d231151c2
  | 7, 2 => 0x624cbc8961c56d4a61a383066062d4eb60180189601628c4600abe5d5f722f0b5f57bf115ee2a07c5ee1b02f5e9093a95e66253d5e1180a65e0501665dce195b5ca815a85b5bdba75ab442b95a730baf59b50b985935f44958d434bc58aeebd258a9aa6c58990b0c57d99d44576a844c56167e7d55e5f96d54b8002b54ac58c25497707f548ca5af52d7e4e8516f604e50eb917450976411508cb8124e3b135b4e16b4324dcf46d94d7b36354d77ae3e4d50de364d1143fc4ce2e5164bb8176e4b5089d24a8940464a7f52a849ecb05c49432ed848eba98647690df247358df846b8ecfa45553f884509993d44f1f74244e7afdf448f6a41446036eb444ba4a1
  | 7, 3 => 0x8406884283b9db7f8323c83582af60f182649a2082256fa281f6410c81ae02be815d8ac98159c9f08108878c805cd3f88055bef77f87326d7f576fa07f36b2df7eb7bd647e0913087d6d98b07b92d5907b7562417b4e07a07b35e3317b229eb9786f4539783206b677b1e1af7787a42877603fc975d861e6753bd1fc7477b38174175eca736fb26a735dacb97318b35072e38dfd72311bb171cd02fa71ca70c67115f521708c04e06fc0e0e16f00b5866ebbd1db6cf2899a6cb568e46c3714726c2c8a2c6af3971569c458036975075f69745b96686e0eae66a8c5f86522b22b63ede77363e0daa3637776d76310ce01628c7f9c6281a6b6626461766261d50e
  | 7, 4 => 0xa29fc919a255624fa18c6aafa154503aa13bc272a11191f4a0c71ed79f28f5979df63ebb9d68ba619d65f69e9d1992669c997f799c542b6c9bf182d39bda8e5b9b3f56e29afed0ac9af5a81a9a9a9c9d9a552cae9a4fd72699c8247997ad9c0c96bc8774964f252a961fefa295cf48e8956f33f794e526a0944900c69380978593771c3b9346fd6091dfec0f91c827d090faa9729058e3418ff1716e8ef0ae648ee7d42a8e40b9f28df3f5888de839ff8cc987238c939ae38c8b76198c53eb798c28a32f8bba7e6e8abfe65b8aa6c8a88a45de9d8a0e8f9289c1a6978952466988db1f0e872978bb862eae2a8615e1e785ad787d85853f94848f919484517440
  | 7, 5 => 0xbe8e421abe31eb63be148571bde36e66bd816734bc346a2ebc1a0e58bbc864ccbb8f9513bb22517abae5cfe9ba89de1aba3d9ccfb9344ae2b808e0acb7df36a2b6232706b5b98a1cb55bb435b50fd65fb4e29900b40f1e9bb398956eb3615525b3269d65b29ec00bb2789a5bb2754e97b1935d20b1650387b130974bafa095e0ae78864dae532b4aac8b231fac8a265fac5bd2c7ac484c9dac2c6002abe58abcaafa63baaab19a0eaaaa1b96aa82b737a9ae4710a9ad68a9a9438aeea872fa8ea83b9656a82e5aaba82d0691a74611afa728727da71e3005a6ff85f0a66ecf14a638dc61a631103fa5b70c88a4c3c76aa4827ba0a363877ba32d20a8a2d4b0bb
  | 7, 6 => 0xdcd3cf97dcbe153ddc7fb8ebdb608901db00cd9cdae355f5da208f12d9c529f5d8c49050d8c02ba6d7444a92d72631afd713c291d6724d8dd582a74bd4f474f5d4a27a0dd40d082cd39d0fdcd39c51fed371964ad2b2fcdbd29feb48d24ea790d130158dd0d258e5cfcce651cf007eb0ce8cb071ce143b7dcdd53e1bcd679067cd3d5fe9cd0c32d0cd0551eecb8040fecb48cbdbcab28e00ca1c9b28c9cbe29ac945605bc81d50c8c7e8a119c7846e85c77695eec639282cc61e73d1c5734682c5321e52c45b5bbfc45af3f8c42256e7c3b79ac5c36caec7c313fc70c266cccdc1e4bbe9c18604b2c16ce0f6c135ab9dc106b646c0ea92d0bf1129d9bea24833
  | 7, 7 => 0xffdf7e45ffd52eb8fecbb93dfe4105c2fe3e28e3fe0f0de1fdfcc605fd3aee6dfb53730dfaa106b5faa06856fa6aafb5fa3a7202f9ff19d6f8a1f053f870220ef7ec93e9f637def2f5aa601df50fedf3f45e0903f43c3181f37b5fc6f32ad085f2c19cc1f264f621f024e4b7f006f6cdef717887ef5f7cd1ef2a0340ef1f004cef06bc65ee5c41c7ee28c7bfedbe51e7edb1d2a7ed1660c5ecb0f16cec7b63b4eb9bdaf6ead95065eac6a51be9061e23e8da51a7e7dad2e7e7ca40d7e7b36e88e69c1567e668c321e48a0dede3d9d697e3b0db78e2c5ee10e14cbadce123dac1e01c9ac7dede61eadebad3e1de12c691ddf7d628
  | 8, 0 => 0x1f6c42e51f598dcd1f233dd11e995aee1dedaf2f1cca14431c92f1f71c4f9d401c149d851bfa5e071b23c1681aea0a4d1ac0a68719fb91bb19a1e11619056fde18d249fc17beeb92179e925316b9bea0168f19c116864f0b165c071915ecdf7b143b447a13f2b34813e03d4013b9b29913172ba7127e0843126a08af12034bf411aa665d1134d98b11337061104e869c100673930fc3b1df0e0815b50dd52f760dadfa5a0c773f860c5d09e50bfe0a830a5094c20a1fa6d609d68ccf09b19a350833f081072f7f9a06f173f9068a022605dedabf0540d19f053879fc04c063540449746d03b7b653039fa6b50335e21d02364b0c0207384501203cb5011ae94c
  | 8, 1 => 0x4210a9cf41a5e6104129e34b41063c8740fbaa5140c7e70740bb7374404f1c0b3ef803273ea9d6383e95daab3bef7fd43ac240543ab903833a5d6d8d3958a0f338e13390378e462f37839df3370701ce3674907336703f89360b263135c8138a3562c8a7353ad8eb34f241283499b975340a2dc33376bc3432f7a626326090e23211bcff316461b03157935130ef0df92f34f8b32e5ad0f42de250752dbc729b2ca599e42c54b4db2badc3472b7606152b6edaf12b61d0852b0027cc2a23fcd8299e18fb2946da27281f54352629e4ba2603f20d25195b0f25050bbd24ebbc0223f844cb22a83ace2287bfa02174613620e76f1520d53b2f20d44a15209f6777
  | 8, 2 => 0x63ce40ab62e4a82462c0d36d627108f9626562396256236e623d59bb61ea5a3f61aab76f619d587e615fcb7161437d3a60e283725ffebdc45fe8db155fbbd8765faa0f485f0070025ed814615ec0cb825e10b92b5d9313835d220a4f5cd9d4965afc647f5abc8ed05ab1743c598bd02358e90c75586cdc5d5709eed655eec6f454faa4b653064a72527d522c5169f3c250a5f51e4fb656414f23b3f54ef8d9b44d654bd94d1f0d0a4c976bcf4b7de2204b68370a4ac120834a13c5714a0491af4999d4f8498e80824881287348729a87485d335648262bfc4719203d465f8381454ab35b4518904744fac76444bce07c4464ac9d442689d9431145a44273a13c
  | 8, 3 => 0x7be224367b71e4607b4f81ea7ad9d9d47a915ed17a72d5957a4a86af79fa243b79eac4a4796de2c778bbf1df78684b4e7761408c75d3546875a33844758352767546e97a7506df3b74b531aa748f851c7432ac4a73ffdffa73f2d57473c806ee723112c2716e180b712eded36ffad12e6fe72bac6fe334a96fdeeb236fa584746f596f0e6efb5b9c6ecbe70b6e9f6f316dc9ac696dc0f7796db13d6a6d7021b16be59fe46bdfc9916ad4c2396a2305c369a020e969982383698745fb6905f1de687be4eb686b79bd67fd978d67c38335670c27f96673a3f36633c4bb65a9e55465a3f96a658d4dec650d018564fe0ced64720474640b0b2163edca6b63e0daa3
  | 8, 4 => 0x99f3538199a889eb99563c299953801d980b9786973ed5bb971b78fa971576b395cf9faa95beaa369467970093ef512a92e93b1e92e0a5cc92b76c1d92271bc391da7f8391afc44b9176e311916cbbed904481bd8fd5b8278e6174548dec59b18d7050208d2efb318cf9d90f8ca08ee28c564a1f8bd5dd3d8ac958be8a74a4cd8a31c075890870db887fc317873a781286ca8c498679d8ee8552cf1784a4eb098497159a848e733984554d6184515c6283f51b8583eba4b283b9db7f8379858d8335bccb82912c5381a96b4a81825f1680f84f09805cdfa18059a2527fe33ba27f4e6f717f3218677e66cd0b7df89e587dbe67387d7af2fe7cd1c3137c513942
  | 8, 5 => 0xb5f3d32ab5e47cb5b54ee1f2b3a73663b392267eb36f1e86b359fd8cb3294770b2840b19b27fe60fb270e6dfb1c03c6db1b9b89cb1835a13b169cd1db12b8a76b0ba412eafe6373aafc8a233af9765d9aec60e88ae31833aae13f666adb40031ad2b887fad236b49ac905a35ac857047ac03c689aba72f48ab8343f3ab623f55aa8f5ebaaa82b737a9dcb0daa8aceb89a87d0737a854886da7d6ccb2a787170ba7451c10a6c36e48a69ea38aa6802427a5b90342a54897d8a2dc573ea29f25d4a2856c09a22ad984a1227608a0cdf1f5a02f27bea01ea3699f4f019a9e6b37349e3da5289e2ebeaa9d99e6009d7dd3be9d74f3089b2729919a6fb1559a24df75
  | 8, 6 => 0xd3360f72d303e22ad2ef6187d2ef3c3dd2e7ae7fd220727dd1bae1c4d12c9509d0a58c92d0a04b2ccf7e006acf539ec1cf2bfc21cee4c0d7cdfdc547cdb73d60cd75390ecd087d4bccaea0ebcbf8a2e1cb56e80ccb0bf4d2cad798a1cacc134fcaada87dcaa8a944ca67492fc9d4a6e3c93813c2c9317ce4c88e04d1c7b2b977c78ef939c6961c3bc665ab70c401c7bcc3c94e1ec397ce49c28895cfc2838668c2054b3fc1c961a3c0b1d38bc01f313fbf932072bf203be4beaa9bedbe46a967bd24942abd248dbdbca76cc7bc493651bb73ec4ebaf6b536bac7e909ba84f501ba6aaffcba5dd02cb94a71c2b8c5c946b87c35b6b7309290b7304f88b6c6f64c
  | 8, 7 => 0xef56e089ef3c85c6eea3c862ee43f5cfed85d66ced1a26b6ec49cb77ec1f0af9eb9a0147eb6e52dfea6b2033ea52f08fe9c11186e9ac4e8ae955a311e87f2d23e857eb01e6c9add1e6b6c017e690bc7fe5b3348ae548998ee4f1973be4ee52bee48b24f7e3e7eb29e3db6be9e39c45fae387b90ae3508530e2b31bb3e2747623e2699555e205a717e1daa23be1b418c1e052c65fe04b7191dff6d8e6dfdc66f4df995cf2df632782df333469ded08536de2301cddd4e61d9dcdb46dbdcae7700db9571fcdb1f1e4fda67937eda5b0236da3e4308da3bba91d9ce1a0cd98b05fad980a4dad8bf007fd8a178c2d85ec19bd6d9413cd4d822c1d4950c5cd4029aa7
  | 8, 8 => 0xff8781e4ff4ee851ff3f6627fea82cddfe1aa226fe02d276fdcbb131fdae81a5fdaccfecfc481500fb8c9ad2fb7f6cb6fb0a9540fa5cdbbbf9ca396ff9305a69f886cad6f8213c27f7e6f7f4f77dd32df7705476f7022c30f6ba45b7f6b1a46cf5fca222f5d284e5f589f083f523c883f50052a3f4ea3e47f4d53b27f4a87c20f4292db4f4062968f3b5d1abf1551f9cf0cb414af0ca0198f08bbb4af023cf4b
  | 9, 0 => 0xfbb07c3fd54d50f2b777c4cfac905a359222e7706aa615616992b6f763e0daa3475dbbe84328eb013d421e4436c21e23343d60ba31caa44b2eaf12402a92cbe4227957f715d5932112859ef011f2fca40542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x5010100000091a8400000000014040702e620a8220100000434d4200c0b9882a08804000000041040400000002808080000018d4200000006a21a4000000002350800000000028080800000005010100000861a8400000000a35080000001826a100000003510d200
  | 6, 0 => 0x2082020040459400c080000000000000000000000004001b84a80c604000000035040000000000000080000460952020000000208206000000041040c0000000820818001e36095302000006a188400000001235080000011b04a981000002509520200000000a02060060505410c08006e12a8098100000000d410000000002082060000000410404000000082080801814150430200000000a020600000d4018800006e12a20981000003501220000000c012a404000000035040000000008208180000008d4200
  | 6, 1 => 0x6a02440000000000000040000000820808000000000001000006a01440000000d82548080000000000028010c6110d30200000011a840000000d432080800e620a8218100101165003020003c6c12a6040037095048c0800000008208080000068d4200000006c12a40400000d443480000000246a1000000000104101000006a1aa4000000000000000000000000002800c4460c5302000000020820200000001404040000000820808000035012200000000d1a84000000108254808000021a6a1000000000000001
  | 6, 2 => 0x31a8400000010d35080000000346a10000000350c12000000000208202000000000000800000000000280000008d4200001b84a8246040047440104c0800000346a10000000018d420000000869a840000000000000140000000000028000000000005000006a21a400000000035040000001826a100001c4434d430200000000a020600000d410480000000006a08000000008d420000000c212a40400000d440480000001b04a90100000001041010023a2008260400000d401880000001826a1000000000050101
  | 6, 3 => 0x104103001b84a80c604000000000001400000000000200000018d42000000000000000000000041040400000006a08000002360953020000000208206000000014040400000002808080000008d42000000000208202000000000000c00000144a9010000020095202
  | 7, 0 => 0x51a8404000000000000c00000006a08000000028d420200000002082020000000058400000000000002800000000e100000000301c40400000003504000000000000030000000000001000000501c40400000d825480800000140710100000460c5202000000502440400001191008080000000000008000000000004000004a81c40400000003504000000000000030000000000000000000002c200000000000001000002302a901000006540e202000006c12a404000000004840000000000308000000000d4100
  | 7, 1 => 0x2000000035040000003282090100000000d4100000000001c20000000000000000000000000008000000000001000000000000a0000000000018000000000000000000000000600000001a8200000000000000c00000006a08000000000000060000000000000000000000000c00000004a881000000000000100000071a8404000000005840000000000000280000000000060000000000006000000003840000000006a08000000000d4100000000000000c00000000000040000000000030000000841202
  | 7, 2 => 0x901c4040000099350808000000000000800000000e1000000000000006000000000840000000000908000000028122020000005024404000000240480800000000000100000000000040000005024404000004101880800000000000080000401012020000000000000000000000001800002288a90100000000d41000000000000000000000000001400000000000300000000d4100000004a8244040000000350400000000009080000000000210000000001a8200000000000001000000006a080000000000e100
  | 7, 3 => 0xc200000000000000400000006a08000000000d41000000000000006000000000000c00001b04a9010000000000001000000000000c000000035040000000000908000000000000050000000014204000000640480800000000000180000000d4100000006c12a40400000c135080000000246a101000000000610000000001a8200000000025440800000000000300000000000060000000000002000000000001800000000000100000008d4200000000000c200000000000001400000006a08000000350d5202
  | 7, 4 => 0xc00000d82548080000000000018000000000000000000000000200000000484000000000000030000000000001000000000000a00000d8254808000012a071010000000000000000000000000a000000000001400000006a08000000068952020000000000000000000035040000001b04a9010000036095202000000000000c000000000001400000006a08000000018d4200000006c12a404000000000000c000000000000800000584120200000869a8400000000000000400000040310100000000d4100
  | 7, 5 => 0x60000000000018000000000002800000000000300000001a820000000000000180000308869010000000000005000000001c200000000000840000000006a0800000060504202000006c12a404000000000001400000040b10100000000161000000000000004000001505080800003180b10100000000d410000000000000080000000000000000000000001000000000e10000000000000000000016404808000032a07101000000000000100000ca81c4040000000048400000000000000000000000e100
  | 7, 6 => 0x6000000e350800000000009080000000000e100000000000000c000000000000000000000000300000000021000000000000002000001601880800000000000280000000d4100000006c12a404000000000000400001b04a9010000036095202000004a824404000000000001400001b04a90100000000000010000000000006000000000001800001b04a90100000000000030000000000006000000000000800000346a1010000000000000000006c12a404000000000001400000006a0800000040101202
  | 7, 7 => 0x508240400000002104080000000000028000000006100000000000000c000001a2548080000000000000000000000000000000000000c000005415480800000000000280000000000040000000000002000000035040000000006a080000000000a10000000001a820000000000484000000000000020000000000002000000000000200000c431480800001b02a9010000036095202000000000000c000009935080800000000000300000000000010000000024200000019432480800001b04a9010000065105202
  | 7, 8 => 0x209a84040000000000018000000000000000000000000500000000242000000000000010000008020901000000000a100000000000000a00000000000140000000000000000000000000000000000000c000000000000000001b04a90100000000000040000000000004000000000000c0000000000018000000000003000000000000a00000003504000000082071010000000000001000000000000400000003504000000000000000000000016100000000000000c0000000350400000021a861010000000006100
  | 7, 9 => 0x6c12a404000000003840000000006a0800000000000002000000000420000000020288080000000000028000000000006000000002c200000000e404808000000000001800000080a202000000002c200000000005840000000040510100000000d410000000c0a0840400000000000140000000000018000000000003000000000000200000d82548080000000000008000002901202000000112a404000000000000000002302090100000000000030000000000008000000000001400000006a0800000000000002
  | 7, 10 => 0x500c404000000000001000000000508100000008d42020000000000002000000000000800000006a08000000000000010000000004200000000000000000000000000300000000c8102000006c12a4040000195038808000012a031010000004841202000000000000800001944348080000000000018000000000005000000000000800000d440480800000006a0800000060504202000000000000c00000c4350800000000000002800000000000000000869a8404000000000000c000000000000000000080e202
  | 7, 11 => 0xa000000000001000000000b08000000000d4100000000000c20000000000000040000024809010000000000003000000000000c00000000000000000000000020000000000003000008c082404000000000000c000000000001800000000000400000001a82000000000028400000000c071010000000000006000000000000a0000040104808000002c031010000000000006000006c082404000000035040000001b04a9010000000000003000000000000600001890588080000000010800000002806202
  | 7, 12 => 0xb0244040000000350400000000000000800000000000600000ca18a404000000035040000000006a0800000000000001000000b014404000001602880800000344a9010000063105202000000000000a000000000840000000000000180000000000000000000000006000001235080000001826010100000000d4100000000000c2000000095104808000000000001800000000000000000000000080000002048808000000000000000000000000200000000242000000000008400000000c6a1010000000000004
  | 7, 13 => 0xc000000000000400000044a901000000010410300000001a820000000d435480000000000000280000000161000000000000004000000001840000001b0209010000000016100000004aa02404000000000000000000000000180000650c1202000000000000200000120188080000000000000000000000006000000000c20000000c43508080000000000020000036095202000000000000c0000000000018000030886901000000580e202000000000000000001054108080000000000010000000016100
  | 7, 14 => 0x200000003504000000000000008000025406202000000000420000000000000180000000000008000005812202000000002c200000000000001800000006a08000000068d420000000001a8200000000000000c00000b2801010000000000001000000000000a00000000000180000000010800000000000002000000000000600000003504000000000000008000000002100000000001c20000000981048080000000070800000000000006000000000000600000000000100000000000018000000000005
  | 7, 15 => 0x5000000002420000000000000140000328209010000000000006000000000000000000003504000000000000030000000104101000000000000600000000000040000000000008000000006100000000000000000000000000100000000820818000000000000000000000c200000000000000c00000000000200000304d4202000000000000a00000000000040000000000030000036095202000000002c200000000014040c0000000000000000036095202
  | 8, 0 => 0x8220400000000000180000000000010000000000005000000002420400000000000140000000000000000000000004000000000000200000000000140000000428810000000000001000000000000000000000484080000000000000000000000003000000000c204000000001840800000000000200000000401020000000000000000000041040800000000000200000000000000000000000000000000000000000000000908100000000000060000000000006000000000000c0000000000018000000012102
  | 8, 1 => 0x6000000030440800000000000100000000951020000000000000000000000001400000004a8810000000000005000000012a204000000000001400000000000000000000000020000000208204000000000000000000004a8810000000105102000000001c204000000003840000000000000300000000d41020000000218204000000025440800000000000000000000161000000000024200000000000000400000000000080000000000050000000014204000000000840800000004a88100000000c5102
  | 8, 2 => 0xc00000003144080000000000010000000000001000000000000000000000000000000000000030000000000004000000000000a000000000000400000000000300000000c11020000000000004000000000001800000004a8810000000000001000000001c204000000000000000000000000200000000151020000000000002000000025440800000000308100000000000040000000000000000000000000000000006a08100000000d41000000000000006000000000001800000000b0810000000006102
  | 8, 3 => 0x20a204000000000000c000000000000800000000000400000000000000000000000010000000084881000000000e1000000000000008000000005840800000000000000000000000050000000082204000000000001800000000000000000000000020000000004200000000000000800000000908100000000000000000000000000000000004840000000000b0800000000041102000000000000000000000000100000000000000000000000000000000000000c000000000001400000000000000000000d4102
  | 8, 4 => 0xc204000000000840800000004a8810000000000000000000000000800000000084080000000010810000000115102000000000000400000004104080000000070800000000012102000000000c200000000000000000000000000180000000d4100000000000000800000004044080000000070810000000000003000000002c20400000000000180000000000000000000000005000000021220400000000000100000000000000000000000004000000000000c00000000000000000000000008000000002102
  | 8, 5 => 0xa00000000000040000000000020000000000006000000000000200000002544080000000030810000000000006000000000c204000000000000c00000000000100000000000010000000000008000000000000c000000005081000000010d1020000000004200000000004840000000006a081000000000a10200000001aa20400000000000100000000000008000000000003000000000000a00000000384000000000000010000000095102000000022a20400000000084080000000000028000000000004
  | 8, 6 => 0x1a820400000000084080000000000018000000016102000000000000000000000000000000000000030000000114102000000000000000000000084080000000000028000000081102000000001c20400000000000000000000000000000000000003000000000000800000000000000000000000000000000002102000000002820400000000000100000000000008000000000002000000001c204000000001840800000000b080000000000000000000001a820000000000000000000000200810000000000002
  | 8, 7 => 0x2c204000000003840800000000b0810000000000001000000000000c000000000840800000000308100000000000000000000202204000000004840000000000000180000000000030000000000002000000000000000000000a8810000000000002000000000000c00000000000080000000000018000000000004000000000000000000000000000000000010810000000000000000000000c20000000000084080000000000008000000002102000000000000200000000000000000000000000000000000000
  | 8, 8 => 0xc000000000000000000000b0810000000114102000000000000800000000184080000000000020000000054102000000000000000000000084000000000090810000000000004000000000c2040000000104408000000000000000000000e102000000000000c00000001544080000000000010000000006102000000002a204000000000000c0000000010810000000000005000000002420400000000584080000000030810000000000004000000001420400000000000000000000000030000000000005
  | 8, 9 => 0xaa20400000000000000000000000030000000000006000000002c204000000000001800000008688100000000061000000000000008000000000000800000000000000000000161020000000000000000000001840800000002a0810000000000006000000000000000000000000180000000000018000000101102000000002c204000000000000c00000000000200000000c4102000000000000600000003504080000000030810000000000003000000000000800000000584000000000000030000000000005
  | 8, 10 => 0x6000000000000000000000708000000000d4100000000000000c000000000001400000000108100000000000000000000000006000000000840000000000b0810000000000000000000000000a00000000000080000000648810000000095102000000000000c000000004840800000006488100000000c41020000000000004000000005840800000004a88100000000000000000000028204000000000000c00000000b0810000000012100000000000000600000000584080000000000010000000000000
  | 8, 11 => 0x14000000000002800000000000300000001a82000000000038408000000000001000000010c102000000020020400000002544080000000090810000000000004000000002c204000000000000c0000000000008000000000000000000002c200000000020440800000000000080000000c110200000000000080000000000000000000000000000000000a102000000000420400000000000100000000050810000000016102000000000420400000000000040000000000010000000000005
  | 8, 12 => 0x10000000000001800000000e102000000001420400000000484080000000000000000000000004000000000000c0000000000014000000007081000000000e10200000000000040000000000010000000000002000000000a10200000001a8204000000025440800000000000180000000000000000000000004000000002840800000000000100000000d4100000000000000000000000184080000000030800000000000004000000000c20400000000000180000000000000000000000003
  | 8, 13 => 0x284080000000010810000000016100000000000000c00000000484080000000000030000000000000000000001c200000000000000000000008688100000000021000000000200204000000000000c00000000000180000000d4102000000000000a00000000184080000000000000000000000005000000000000c00000000000140000000000010000000000006000000000000c000000025440800000006a08100000000d4102000000000000c00000004044080000000090800000000000001
  | 8, 14 => 0x1c20400000000000040000000030800000000000002000000000000200000000000100000000070810000000000002000000000000c000000004840800000000508100000000121020000000000006000000000000c000000007081000000000a1020000000000004000000030040800000000000180000000d4100000000000000000000000284080000000000020000000000000000000010a20400000000384080000000000010000000000000000000000420000000000000000000000000030000000016102
  | 8, 15 => 0x24200000000000000800000006a081000000000000600000000a8204000000025440800000000000180000000d41020000000014204000000003840800000000000200000000000000000000004200000000035040800000004088100000000000030000000000006000000000000c00000000000180000000d410200000000142040000000000018000000000002800000000e1020000000014204000000000001800000000b08100000000000020000000000000000000035040800000000908100000000d4102
  | 8, 16 => 0x12a2040000000018400000000009081000000001610000000001a8204000000025440800000004a8810000000000002000000000000a000000000000c00000000908100000000d41000000000024204000000000001800000000000100000000c01020000000000000000000035440800000000708000000000d4102000000000c2040000000038408000000000002000000000210200000000000000000000000010000000000002000000000e102000000000000000000000000180000000000020000000000004
  | 8, 17 => 0x212204000000000001800000006a0800000000012102000000022a204000000000001400000000308000000000c4102
  | 9, 0 => 0x400000000000080000000000000000000000000000000000000400000000000000000000000010000000000000000000000000400000000000080000000000010000000000002000000000000400000000000080000000000010000000000000000000000000400000000000080000000000010000000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_123 roots_123 8 s ws hint
  | 1 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 2 => checkCutEntry dom_119 roots_119 9 s ws hint
  | 3 => checkCutEntry dom_95 roots_95 7 s ws hint
  | 4 => checkCutEntry dom_126 roots_126 7 s ws hint
  | 5 => checkCutEntry dom_62 roots_62 6 s ws hint
  | 6 => checkCutEntry dom_63 roots_63 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 51 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 18 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 18 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_80 : ∀ i, 80 ≤ i → i < 94 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 80 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 94 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80)))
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
private theorem z6 : ∀ i, 0 ≤ i → i < 288 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)) (range_split (range_split z6_208 z6_224) (range_split z6_240 (range_split z6_256 z6_272)))))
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
private theorem z7_624 : ∀ i, 624 ≤ i → i < 627 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 624 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 627 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 z7_256) (range_split z7_272 (range_split z7_288 z7_304))))) (range_split (range_split (range_split (range_split z7_320 z7_336) (range_split z7_352 (range_split z7_368 z7_384))) (range_split (range_split z7_400 z7_416) (range_split z7_432 (range_split z7_448 z7_464)))) (range_split (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544))) (range_split (range_split z7_560 z7_576) (range_split z7_592 (range_split z7_608 z7_624))))))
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
private theorem z8_416 : ∀ i, 416 ≤ i → i < 432 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_432 : ∀ i, 432 ≤ i → i < 448 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_448 : ∀ i, 448 ≤ i → i < 462 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 448 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 462 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split z8_112 (range_split z8_128 z8_144)) (range_split (range_split z8_160 z8_176) (range_split z8_192 z8_208)))) (range_split (range_split (range_split z8_224 (range_split z8_240 z8_256)) (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320))) (range_split (range_split (range_split z8_336 z8_352) (range_split z8_368 z8_384)) (range_split (range_split z8_400 z8_416) (range_split z8_432 z8_448)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 39 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 7 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 39 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (22685492237259579842002409658507023711 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.and, [5, 1]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [12, 4]⟩, ⟨.and, [10, 11]⟩, ⟨.and, [9, 13]⟩, ⟨.or, [14, 15]⟩, ⟨.not, [16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_95980__k11_aux

theorem PEqualNP.Outside.V_meta_95980__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685492237259579842002409658507023711 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685492237259579842002409658507023711 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_95980__k11_aux.upper, PEqualNP.Outside.V_meta_95980__k11_aux.lower⟩
