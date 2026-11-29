import OMAStatements.S_mo_131248

open CategoryTheory MonoidalCategory

private def tw (a b : Bool) : Bool := a && b

theorem OMA.solution : type_of% @OMA.S_mo_131248.main := by
  let _ : SmallCategory Bool :=
    { Hom := fun _ _ => Bool, id := fun _ => false, comp := fun f g => f ^^ g,
      id_comp := Bool.false_xor, comp_id := Bool.xor_false, assoc := Bool.xor_assoc }
  let biso (a b x : Bool) : a ≅ b := ⟨x, x, Bool.xor_self x, Bool.xor_self x⟩
  let ts : MonoidalCategoryStruct Bool :=
    { tensorObj := fun _ _ => true
      whiskerLeft := fun a {b c} g => g ^^ tw a b ^^ tw a c
      whiskerRight := fun {a b} f c => f ^^ tw a c ^^ tw b c
      tensorHom := fun {a b c d} f g => f ^^ g ^^ tw a c ^^ tw b d
      tensorUnit := true
      associator := fun a b c => biso true true (tw a b ^^ tw true c ^^ tw b c ^^ tw a true)
      leftUnitor := fun a => biso true a (tw true a)
      rightUnitor := fun a => biso true a (tw a true) }
  let _ : MonoidalCategory Bool :=
    { ts with
      tensorHom_def := by change ∀ x0 x1 x2 x3 x4 x5 : Bool, @Eq Bool _ _; decide
      id_tensorHom_id := by change ∀ x0 x1 : Bool, @Eq Bool _ _; decide
      tensorHom_comp_tensorHom := by change ∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : Bool, @Eq Bool _ _; decide
      whiskerLeft_id := by change ∀ x0 x1 : Bool, @Eq Bool _ _; decide
      id_whiskerRight := by change ∀ x0 x1 : Bool, @Eq Bool _ _; decide
      associator_naturality := by change ∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 : Bool, @Eq Bool _ _; decide
      leftUnitor_naturality := by change ∀ x0 x1 x2 : Bool, @Eq Bool _ _; decide
      rightUnitor_naturality := by change ∀ x0 x1 x2 : Bool, @Eq Bool _ _; decide
      pentagon := by change ∀ x0 x1 x2 x3 : Bool, @Eq Bool _ _; decide
      triangle := by change ∀ x0 x1 : Bool, @Eq Bool _ _; decide }
  let _ : SymmetricCategory Bool :=
    { braiding := fun _ _ => biso true true false
      braiding_naturality_right := by change ∀ x0 x1 x2 x3 : Bool, @Eq Bool _ _; decide
      braiding_naturality_left := by change ∀ x0 x1 x2 x3 : Bool, @Eq Bool _ _; decide
      hexagon_forward := by change ∀ x0 x1 x2 : Bool, @Eq Bool _ _; decide
      hexagon_reverse := by change ∀ x0 x1 x2 : Bool, @Eq Bool _ _; decide
      symmetry := by change ∀ x0 x1 : Bool, @Eq Bool _ _; decide }
  intro hall
  obtain ⟨r, φ, hr, he⟩ := hall Bool
  have hrb (b : Bool) : r b = b :=
    (by decide : ∀ x c u d : Bool, c = ((u ^^ tw true x ^^ tw true d) ^^ (c ^^ false)) →
      c = ((u ^^ tw false x ^^ tw false d) ^^ (c ^^ false)) → d = x)
      b (φ true).hom (φ b).hom (r b) (he true b) (he false b)
  exact Bool.noConfusion ((hrb true).symm.trans ((hr true false ⟨biso true false false⟩).trans (hrb false)))
